import IndexTheory.Index.PrequantCohomology
import IndexTheory.Index.PrequantCircle
import IndexTheory.Index.PrequantCovector
import IndexTheory.Index.S00bPrequantization
import Mathlib.Tactic.Linter

/-!
# Prequantization (S8, S9): every integral class is prequantized

For a compact Hausdorff smooth four-manifold `M` (no simple connectivity is needed) and
`a ∈ H²(M; ℤ)`:
* `exists_closedForm_integral` gives a closed two-form `Ω` with `deRhamHom [Ω]` the image of `a`
  and a real `1`-cochain `γ` with `∫Ω - δγ` integer-valued;
* at every point `x` there is a global one-form `θ_x` with `dθ_x = Ω` near `x`
  (`exists_global_primitive`) and a chart ball `U_x` about `x` inside that neighbourhood, with a
  Weil potential `P_x` (`exists_weilPotential`);
* the transition functions `L_ab = exp(2πi (P_b - P_a))` (indexed by the points of `M`) satisfy
  the cocycle law exactly, and near every point of `U_a ∩ U_b` they agree with
  `C · exp(2πi g)` for a smooth `g` with `dg = θ_b - θ_a` (`exists_local_transition`,
  `circleExp_local`), so `L_ab` is smooth there and `L_ab⁻¹ dL_ab = 2πi (θ_b - θ_a)`.

Hence `prequantization : Prequantization M` and `allPrequantization : AllPrequantization`.
-/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open IndexTheory.Index.Spin4.CocycleRefinement4
open scoped Manifold ContDiff Topology

namespace IndexTheory.Index.PrequantizationProof

open IndexTheory.DeRham

local notation "E4" => IndexTheory.Euclidean4
local notation "I₄" => 𝓘(ℝ, IndexTheory.Euclidean4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold I₄ ∞ M] [T2Space M]

/-- **Prequantum data** for a closed two-form whose integrals over smooth singular
`2`-simplices are integers up to a coboundary. The cover is indexed by the points of `M`. -/
theorem nonempty_prequantumData (Ω : DifferentialForm I₄ M 2)
    (hΩ : DifferentialForm.exteriorDerivative Ω = 0) (γ : SmoothCochain I₄ M 1)
    (hint : ∀ σ, deRhamCochainMap 2 Ω σ - smoothCoboundary 1 γ σ ∈ intReal) :
    Nonempty (S00bPrequantization.PrequantumData Ω M) := by
  have h1 : ∀ x : M, ∃ (θ : DifferentialForm I₄ M 1) (N : Set M), IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, DifferentialForm.exteriorDerivative θ y = Ω y :=
    fun x => exists_global_primitive Ω hΩ x
  choose θ N hNo hxN hθN using h1
  have h2 : ∀ x : M, ∃ r > 0, Metric.ball (extChartAt I₄ x x) r ⊆ (extChartAt I₄ x).target ∧
      (chartBall E4 x r : Set M) ⊆ N x :=
    fun x => exists_chartBall_subset x ((hNo x).mem_nhds (hxN x))
  choose r hr hb hrN using h2
  have hθU : ∀ x, ∀ y ∈ chartBall E4 x (r x), DifferentialForm.exteriorDerivative (θ x) y = Ω y :=
    fun x y hy => hθN x y (hrN x hy)
  have h3 := fun x => exists_weilPotential Ω γ hint (θ x) x (hr x) (hb x) (hθU x)
  choose P hP using h3
  have hloc := fun (a b : M) (y₀ : M)
      (hy₀ : y₀ ∈ (chartBall E4 a (r a) : Set M) ∩ chartBall E4 b (r b)) =>
    exists_local_transition Ω γ (chartBall E4 a (r a)).isOpen (chartBall E4 b (r b)).isOpen
      (hθU a) (hθU b) (hP a) (hP b) hy₀
  let L : SmoothCircleCocycle I₄ M M :=
    { baseSet := fun k => chartBall E4 k (r k)
      isOpen_baseSet := fun k => (chartBall E4 k (r k)).isOpen
      indexAt := id
      mem_baseSet_at := fun x => self_mem_chartBall x (hr x)
      transition := fun a b y => Circle.exp (2 * Real.pi * (P b y - P a y))
      transition_self := fun a y _ => by simp
      transition_comp := fun a b c y _ => by
        rw [← Circle.exp_add]
        congr 1
        ring
      contMDiffOn_scalar := fun a b y₀ hy₀ => by
        obtain ⟨g, B, hg, hBo, hy₀B, hD, -⟩ := hloc a b y₀ hy₀
        exact (circleExp_local (fun y => P b y - P a y) g hg hBo hy₀B hD).1.contMDiffWithinAt }
  refine ⟨{ L := L,
            θ := fun k y => toCovector (θ k) y,
            «smooth» := fun k => (toCovector (θ k)).contMDiff.contMDiffOn,
            primitive := fun k x hx X Y => ?_,
            overlap := fun a b x hx X => ?_ }⟩
  · rw [chartExteriorDerivative_toCovector, hθU k x hx]
  · obtain ⟨g, B, hg, hBo, hxB, hD, hdg⟩ := hloc a b x hx
    have h := (circleExp_local (fun y => P b y - P a y) g hg hBo hxB hD).2 X
    rw [hdg X] at h
    exact h

/-- **Prequantization** on a compact Hausdorff smooth four-manifold. -/
theorem prequantization (M : Type) [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold I₄ ∞ M] [T2Space M] [CompactSpace M] :
    S00bPrequantization.Prequantization M := by
  intro a
  obtain ⟨Ω, hΩ, γ, hclass, hint⟩ := exists_closedForm_integral I₄ a
  exact ⟨Ω, hΩ, M, nonempty_prequantumData Ω (LinearMap.mem_ker.mp hΩ) γ hint, hclass⟩

/-- **`AllPrequantization`**: prequantization on every closed simply connected smooth
four-manifold. -/
theorem allPrequantization : S00bPrequantization.AllPrequantization :=
  fun X _ _ _ _ _ _ => prequantization X

end IndexTheory.Index.PrequantizationProof

#lint- only unusedArguments simpNF checkType synTaut
