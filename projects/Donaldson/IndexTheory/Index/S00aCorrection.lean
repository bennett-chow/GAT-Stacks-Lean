import IndexTheory.Index.S00aCech
import IndexTheory.Index.CechSmoothCoboundary
import IndexTheory.Index.SpinCDefect4
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linter

/-!
# S00a: the defect of determinant-one overlap lifts is a coboundary

Let `L` be supplied overlap lifts (`SpinCDefect4.OverlapLifts`) on a finite open cover of a compact
smooth `4`-manifold, with transitions of spin-c determinant one (lifts in `Spin(4)·1`), and such
that nonempty intersections of at most three members are contractible.
* `circleDefect_sq`: the central defect `d i j k` squares to one, so it is `±1`;
* `circleDefect_eq_exp`: on each (preconnected) triple overlap it is the constant
  `exp (π i · parity L i j k)` with `parity L i j k ∈ {0, 1}`;
* `parity_even`: the quadruple identity of the defect makes `δ parity` even;
* `exists_correction`: given `CechH3Vanishing M`, there is a `Correction` for `L`. Indeed
  `δ parity = 2 δm` (`S00aCech.exists_two_mul_coboundary`), so `θ = parity / 2 - m` is a real
  Čech 2-cocycle, `θ = δη` with `η` smooth (`CechSmoothCoboundary.exists_coboundary_two`), and
  `λ = exp (-2π i η)` cancels the defect: `λ j k · λ i j · d i j k = λ i k`.
-/

noncomputable section

namespace IndexTheory.Index.S00aCorrection

open Set Real
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.SpinCDefect4 IndexTheory.Index.S00aCech
open IndexTheory.Index.CechSingular (cov)
open scoped Manifold ContDiff Topology

set_option backward.isDefEq.respectTransparency false

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  {ι : Type} (L : OverlapLifts I₄ M ι)

/-- With determinant-one transitions, the central defect squares to one. -/
theorem circleDefect_sq (hdet : ∀ i j x, spinCDeterminant (L.transition i j x) = 1)
    (i j k : ι) {x : M} (hx : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :
    L.circleDefect i j k x ^ 2 = 1 := by
  have h := congrArg spinCDeterminant (L.circleDefect_spec i j k x hx)
  rw [spinCCentralCircle_determinant] at h
  rw [h, map_mul, map_mul, map_inv, hdet, hdet, hdet]
  simp

theorem circleDefect_coe_eq (hdet : ∀ i j x, spinCDeterminant (L.transition i j x) = 1)
    (i j k : ι) {x : M} (hx : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :
    (L.circleDefect i j k x : ℂ) = 1 ∨ (L.circleDefect i j k x : ℂ) = -1 := by
  have h := congrArg (fun z : Circle => (z : ℂ)) (circleDefect_sq L hdet i j k hx)
  simp only [Circle.coe_pow, Circle.coe_one] at h
  exact sq_eq_one_iff.1 h

/-- The parity of the defect on a triple overlap: `1` if it takes the value `-1` somewhere. -/
def parity (i j k : ι) : ℤ := by
  classical
  exact if ∃ x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k, (L.circleDefect i j k x : ℂ) = -1
    then 1 else 0

theorem circle_exp_pi : Circle.exp π = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rfl

/-- On a preconnected triple overlap the defect is the constant `exp (π i · parity)`. -/
theorem circleDefect_eq_exp (hdet : ∀ i j x, spinCDeterminant (L.transition i j x) = 1)
    {i j k : ι} (hpre : IsPreconnected (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k)) {x : M}
    (hx : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :
    L.circleDefect i j k x = Circle.exp (π * parity L i j k) := by
  classical
  have hmaps : MapsTo (fun y => (L.circleDefect i j k y : ℂ))
      (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) ({1, -1} : Set ℂ) := by
    intro y hy
    rcases circleDefect_coe_eq L hdet i j k hy with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcont : ContinuousOn (fun y => (L.circleDefect i j k y : ℂ))
      (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) :=
    (L.contMDiffOn_circleDefect i j k).continuousOn
  have hdisc : IsDiscrete ({1, -1} : Set ℂ) := DiscreteTopology.isDiscrete
  by_cases h : ∃ x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k, (L.circleDefect i j k x : ℂ) = -1
  · obtain ⟨x₀, hx₀, hd₀⟩ := h
    have hpar : parity L i j k = 1 := by
      have hc : ∃ x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k,
          (L.circleDefect i j k x : ℂ) = -1 := ⟨x₀, hx₀, hd₀⟩
      simp only [parity, hc, ↓reduceIte]
    rw [hpar, Int.cast_one, mul_one, circle_exp_pi]
    apply Circle.ext
    rw [hpre.constant_of_mapsTo hdisc hcont hmaps hx hx₀, hd₀]
    rfl
  · have hpar : parity L i j k = 0 := by
      simp only [parity, h, ↓reduceIte]
    rw [hpar, Int.cast_zero, mul_zero, Circle.exp_zero]
    apply Circle.ext
    rcases circleDefect_coe_eq L hdet i j k hx with h1 | h1
    · rw [h1]
      rfl
    · exact absurd ⟨x, hx, h1⟩ h

/-- The quadruple identity of the defect makes the Čech coboundary of the parity even. -/
theorem parity_even (hdet : ∀ i j x, spinCDeterminant (L.transition i j x) = 1)
    (hpre : ∀ i j k, IsPreconnected (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k))
    (i j k l : ι) (hne : (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k ∩ L.baseSet l).Nonempty) :
    2 ∣ parity L j k l - parity L i k l + parity L i j l - parity L i j k := by
  obtain ⟨x, hx⟩ := hne
  have hq := L.circleDefect_quadruple i j k l x hx
  have hijk : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet k := hx.1
  have hjkl : x ∈ L.baseSet j ∩ L.baseSet k ∩ L.baseSet l := ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩
  have hijl : x ∈ L.baseSet i ∩ L.baseSet j ∩ L.baseSet l := ⟨hx.1.1, hx.2⟩
  have hikl : x ∈ L.baseSet i ∩ L.baseSet k ∩ L.baseSet l := ⟨⟨hx.1.1.1, hx.1.2⟩, hx.2⟩
  rw [circleDefect_eq_exp L hdet (hpre _ _ _) hjkl, circleDefect_eq_exp L hdet (hpre _ _ _) hijl,
    circleDefect_eq_exp L hdet (hpre _ _ _) hijk, circleDefect_eq_exp L hdet (hpre _ _ _) hikl,
    ← Circle.exp_add, ← Circle.exp_add] at hq
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hq
  refine ⟨n, ?_⟩
  have hreal : ((parity L j k l - parity L i k l + parity L i j l - parity L i j k : ℤ) : ℝ) =
      ((2 * n : ℤ) : ℝ) := by
    have hπ : π ≠ 0 := Real.pi_ne_zero
    push_cast
    apply mul_left_cancel₀ hπ
    linear_combination hn
  exact_mod_cast hreal

/-- Preconnectedness of the triple overlaps from contractibility. -/
theorem isPreconnected_triple
    (hcontr : ∀ p (σ : Fin (p+1) → ι), p ≤ 2 → (cov L.baseSet σ).Nonempty →
      ContractibleSpace ↥(cov L.baseSet σ)) (i j k : ι) :
    IsPreconnected (L.baseSet i ∩ L.baseSet j ∩ L.baseSet k) := by
  have heq : cov L.baseSet ![i, j, k] = L.baseSet i ∩ L.baseSet j ∩ L.baseSet k :=
    Set.ext fun _ => mem_cov_three _
  rw [← heq]
  rcases (cov L.baseSet ![i, j, k]).eq_empty_or_nonempty with h | h
  · rw [h]
    exact isPreconnected_empty
  · have := hcontr 2 ![i, j, k] le_rfl h
    exact (isPathConnected_iff_pathConnectedSpace.2 inferInstance).isConnected.isPreconnected

/-- **The defect is a coboundary.** Given integral Čech `H³` vanishing, overlap lifts of
determinant one on a finite cover with contractible small intersections have a smooth
`Correction`. -/
theorem exists_correction [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M]
    (hcech : CechH3Vanishing M) [Fintype ι]
    (hdet : ∀ i j x, spinCDeterminant (L.transition i j x) = 1)
    (hcontr : ∀ p (σ : Fin (p+1) → ι), p ≤ 2 → (cov L.baseSet σ).Nonempty →
      ContractibleSpace ↥(cov L.baseSet σ)) :
    Nonempty L.Correction := by
  have hpre := isPreconnected_triple L hcontr
  obtain ⟨m, hm⟩ := exists_two_mul_coboundary hcech L.baseSet L.isOpen_baseSet
    (fun x => ⟨_, L.mem_baseSet_at x⟩) hcontr (parity L)
    (fun i j k l hne => parity_even L hdet hpre i j k l hne)
  let θ : ι → ι → ι → M → ℝ := fun i j k _ => (parity L i j k : ℝ) / 2 - m i j k
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I₄ isClosed_univ L.baseSet
    L.isOpen_baseSet (fun x _ => mem_iUnion.2 ⟨_, L.mem_baseSet_at x⟩)
  obtain ⟨η, hη, hθη⟩ := CechSmoothCoboundary.exists_coboundary_two L.baseSet L.isOpen_baseSet
    φ hφ θ (fun _ _ _ => contMDiffOn_const) (fun i j k l x hx => by
      have h := hm i j k l ⟨x, hx⟩
      have h' : ((parity L j k l - parity L i k l + parity L i j l - parity L i j k : ℤ) : ℝ) =
          ((2 * (m j k l - m i k l + m i j l - m i j k) : ℤ) : ℝ) := by rw [h]
      push_cast at h'
      simp only [θ]
      linear_combination h' / 2)
  have hexp : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (((-(2 * π) * t : ℝ) : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const)
  refine ⟨{ scalar := fun i j x => Circle.exp (-(2 * π) * η i j x),
            cancels := fun i j k x hx => ?_,
            contMDiffOn_scalar := fun i j => ?_ }⟩
  · rw [circleDefect_eq_exp L hdet (hpre i j k) hx, ← Circle.exp_add, ← Circle.exp_add]
    apply Circle.exp_eq_exp.2
    refine ⟨m i j k, ?_⟩
    have h := hθη i j k x hx
    simp only [θ] at h
    linear_combination (2 * π) * h
  · exact hexp.contMDiff.comp_contMDiffOn (hη i j)

end IndexTheory.Index.S00aCorrection

#lint- only unusedArguments simpNF checkType synTaut
