import IndexTheory.DeRham.DeRhamTheoremStarShaped
import DifferentialGeometry.Tensor.Exterior.Poincare
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import IndexTheory.Index.PrequantWeil
import Mathlib.Tactic.Linter

/-!
# Prequantization (S7): local form of the difference of Weil potentials

Let `θ_a`, `θ_b` be global one-forms with `dθ_a = Ω` on an open set `U_a` and `dθ_b = Ω` on an
open set `U_b`, and let `P_a`, `P_b` be Weil potentials for `θ_a`, `θ_b` (with the same cochain
`γ`) on `U_a`, `U_b`. Near every point `y₀ ∈ U_a ∩ U_b` there are a globally smooth function `g`
and an open neighbourhood `B` of `y₀` such that `(P_b - P_a) - g` is constant modulo `ℤ` on `B`
and `dg = θ_b - θ_a` at `y₀` (`exists_local_transition`).

Proof: `θ_b - θ_a` is closed on `U_a ∩ U_b`; it has a local potential `f` near `y₀`
(`exists_local_potential_of_exteriorDerivative_eq_zero_on`), which a bump function turns into a
global smooth function `g` agreeing with `f` near `y₀`. For `y` in a chart ball `B` about `y₀`
the chart segment `σ` from `y₀` to `y` is a smooth singular `1`-simplex in `U_a ∩ U_b`; Stokes'
theorem gives `∫_σ (θ_b - θ_a) = g(y) - g(y₀)`, and the two Weil-potential congruences, in which
`γ(σ)` cancels, give the claim.
-/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory.Index.PrequantizationProof

open IndexTheory.DeRham

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `mvfderiv` only depends on the germ of the function. -/
theorem mvfderiv_congr_of_eventuallyEq {f g : M → F} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv I f x = mvfderiv I g x := by
  ext v
  simp only [mvfderiv, ContinuousLinearMap.coe_comp, Function.comp_apply, h.mfderiv_eq]
  rfl

/-- Alternating maps in one variable are determined by their values on constant families. -/
theorem alternatingMap_one_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : V [⋀^Fin 1]→L[ℝ] ℝ} (h : ∀ v : V, A (fun _ => v) = B (fun _ => v)) : A = B := by
  ext w
  have hw : w = fun _ => w 0 := funext fun i => congrArg w (Subsingleton.elim i 0)
  rw [hw]
  exact h _

end Calculus

section Simplex

theorem faceMap_zero_vertex0 : faceMap (k := 0) 0 (vertex0 : Fin 0 → ℝ) = fun _ => 1 := by
  funext i
  fin_cases i
  simp [faceMap, slantCoord]

theorem faceMap_one_vertex0 : faceMap (k := 0) 1 (vertex0 : Fin 0 → ℝ) = fun _ => 0 := by
  funext i
  fin_cases i
  change Fin.cases (motive := fun _ => (Fin 0 → ℝ) → Fin 1 → ℝ) (slantCoord 0)
    (fun j => zeroCoord j) (Fin.succ 0) _ 0 = 0
  rw [Fin.cases_succ]
  simp [zeroCoord]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Chart segment.** For `y` in a chart ball about `y₀` (with ball inside the chart target),
the chart segment from `y₀` to `y` is a smooth singular `1`-simplex in the chart ball with
vertices `σ(1) = y` and `σ(0) = y₀`. -/
theorem exists_segmentSimplex {y₀ y : M} {r : ℝ}
    (hb : Metric.ball (extChartAt 𝓘(ℝ, E) y₀ y₀) r ⊆ (extChartAt 𝓘(ℝ, E) y₀).target)
    (hy : y ∈ chartBall E y₀ r) :
    ∃ σ : SmoothSimplex 𝓘(ℝ, E) M 1, (∀ t, σ.1 t ∈ chartBall E y₀ r) ∧
      (σ.face 0).1 vertex0 = y ∧ (σ.face 1).1 vertex0 = y₀ := by
  set e := extChartAt 𝓘(ℝ, E) y₀ with he
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hy.2
  let A : (Fin 1 → ℝ) → E := fun t => e y₀ + t 0 • (e y - e y₀)
  have hA : ContDiff ℝ ∞ A :=
    contDiff_const.add ((contDiff_apply ℝ ℝ (0 : Fin 1)).smul contDiff_const)
  let W := A ⁻¹' Metric.ball (e y₀) r
  have hW : IsOpen W := Metric.isOpen_ball.preimage hA.continuous
  have hΔ : stdSimplexAff 1 ⊆ W := by
    intro t ht
    have h0 : 0 ≤ t 0 := ht.1 0
    have h1 : t 0 ≤ 1 := by simpa using ht.2
    exact (convex_ball (e y₀) r).add_smul_sub_mem (Metric.mem_ball_self hr) hy.2 ⟨h0, h1⟩
  have hs : ContMDiffOn 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E) ∞ (fun t => e.symm (A t)) W :=
    (contMDiffOn_extChartAt_symm y₀).comp hA.contMDiff.contMDiffOn fun t ht => hb ht
  refine ⟨SmoothSimplex.ofContMDiffOn _ hW hΔ hs, fun t => symm_mem_chartBall hb (hΔ t.2), ?_, ?_⟩
  · change e.symm (A (faceMap 0 (vertex0 : Fin 0 → ℝ))) = y
    rw [faceMap_zero_vertex0]
    simp only [A, one_smul, add_sub_cancel]
    exact e.left_inv hy.1
  · change e.symm (A (faceMap 1 (vertex0 : Fin 0 → ℝ))) = y₀
    rw [faceMap_one_vertex0]
    simp only [A, zero_smul, add_zero]
    exact e.left_inv (mem_extChartAt_source y₀)

end Simplex

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- A function smooth on an open neighbourhood of `y₀` agrees near `y₀` with a globally smooth
function (cut-off by a smooth bump function). -/
theorem exists_contMDiff_eqOn {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f U) {y₀ : M} (hy₀ : y₀ ∈ U) :
    ∃ (g : M → ℝ) (N : Set M), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g ∧ IsOpen N ∧ y₀ ∈ N ∧ N ⊆ U ∧
      ∀ y ∈ N, g y = f y := by
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) y₀).mem_iff.mp
    (hU.mem_nhds hy₀)
  obtain ⟨N₀, hN₀ρ, hN₀o, hy₀N₀⟩ := mem_nhds_iff.mp ρ.eventuallyEq_one
  refine ⟨fun y => ρ y * f y, N₀ ∩ U, ?_, hN₀o.inter hU, ⟨hy₀N₀, hy₀⟩, inter_subset_right,
    fun y hy => ?_⟩
  · refine contMDiff_of_tsupport fun y hy => ?_
    have hyU : y ∈ U := hρ (tsupport_mul_subset_left hy)
    exact ρ.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds hyU))
  · change ρ y * f y = f y
    rw [show ρ y = 1 from hN₀ρ hy.1, one_mul]

/-- **Local form of the difference of two Weil potentials.** -/
theorem exists_local_transition (Ω : DifferentialForm 𝓘(ℝ, E) M 2)
    (γ : SmoothCochain 𝓘(ℝ, E) M 1) {θa θb : DifferentialForm 𝓘(ℝ, E) M 1} {Ua Ub : Set M}
    (hUa : IsOpen Ua) (hUb : IsOpen Ub)
    (hθa : ∀ y ∈ Ua, DifferentialForm.exteriorDerivative θa y = Ω y)
    (hθb : ∀ y ∈ Ub, DifferentialForm.exteriorDerivative θb y = Ω y) {Pa Pb : M → ℝ}
    (hPa : ∀ σ : SmoothSimplex 𝓘(ℝ, E) M 1, (∀ t, σ.1 t ∈ Ua) →
      deRhamCochainMap 1 θa σ - γ σ - (Pa ((σ.face 0).1 vertex0) - Pa ((σ.face 1).1 vertex0)) ∈
        intReal)
    (hPb : ∀ σ : SmoothSimplex 𝓘(ℝ, E) M 1, (∀ t, σ.1 t ∈ Ub) →
      deRhamCochainMap 1 θb σ - γ σ - (Pb ((σ.face 0).1 vertex0) - Pb ((σ.face 1).1 vertex0)) ∈
        intReal)
    {y₀ : M} (hy₀ : y₀ ∈ Ua ∩ Ub) :
    ∃ (g : M → ℝ) (B : Set M), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g ∧ IsOpen B ∧ y₀ ∈ B ∧
      (∀ y ∈ B, (Pb y - Pa y) - g y - ((Pb y₀ - Pa y₀) - g y₀) ∈ intReal) ∧
      ∀ v, mvfderiv 𝓘(ℝ, E) g y₀ v = θb y₀ (fun _ => v) - θa y₀ (fun _ => v) := by
  set α := θb - θa with hα
  have hdα : ∀ y ∈ Ua ∩ Ub, DifferentialForm.exteriorDerivative α y = 0 := by
    intro y hy
    have h := (DifferentialForm.exteriorDerivativeLinearMap (IM := 𝓘(ℝ, E)) (M := M) 1).map_sub
      θb θa
    change DifferentialForm.exteriorDerivative (θb - θa) =
      DifferentialForm.exteriorDerivative θb - DifferentialForm.exteriorDerivative θa at h
    rw [h, DifferentialForm.sub_apply, hθb y hy.2, hθa y hy.1]
    ext w
    simp
  obtain ⟨U', f, hU'o, hy₀U', hU'sub, -, hf, hdf⟩ :=
    DifferentialForm.exists_local_potential_of_exteriorDerivative_eq_zero_on α (Ua ∩ Ub)
      (hUa.inter hUb) hdα hy₀
  obtain ⟨g, N, hg, hNo, hy₀N, hNU', hgf⟩ := exists_contMDiff_eqOn hU'o hf hy₀U'
  have hgf' : ∀ y ∈ N, ∀ v, mvfderiv 𝓘(ℝ, E) g y v = α y (fun _ => v) := by
    intro y hy v
    have hev : g =ᶠ[𝓝 y] f := Filter.eventually_of_mem (hNo.mem_nhds hy) hgf
    rw [mvfderiv_congr_of_eventuallyEq hev]
    exact hdf y (hNU' hy) v
  have hdg : ∀ y ∈ N, DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction g hg) y =
      α y := by
    intro y hy
    refine alternatingMap_one_ext fun v => ?_
    have h := DifferentialForm.exteriorDerivative_ofFunction_apply g hg y v
    exact h.trans (hgf' y hy v)
  have hαapp : ∀ y v, α y (fun _ => v) = θb y (fun _ => v) - θa y (fun _ => v) := by
    intro y v
    rw [hα, DifferentialForm.sub_apply]
    simp [sub_eq_add_neg]
  obtain ⟨r, hr, hb, hBsub⟩ := exists_chartBall_subset (E := E) y₀ (hNo.mem_nhds hy₀N)
  refine ⟨g, chartBall E y₀ r, hg, (chartBall E y₀ r).isOpen,
    self_mem_chartBall (E := E) y₀ hr, fun y hy => ?_, fun v => (hgf' y₀ hy₀N v).trans
      (hαapp y₀ v)⟩
  obtain ⟨σ, hσ, h0, h1⟩ := exists_segmentSimplex hb hy
  have hσN : ∀ t, σ.1 t ∈ N := fun t => hBsub (hσ t)
  have ha := hPa σ fun t => (hU'sub (hNU' (hσN t))).1
  have hb' := hPb σ fun t => (hU'sub (hNU' (hσN t))).2
  have hstokes : deRhamCochainMap 1 θb σ - deRhamCochainMap 1 θa σ = g y - g y₀ := by
    have h1' : deRhamCochainMap 1 θb σ - deRhamCochainMap 1 θa σ = deRhamCochainMap 1 α σ := by
      rw [hα, map_sub, Pi.sub_apply]
    rw [h1', deRhamCochainMap_apply, ← integralSimplex_congr_of_mem hdg σ hσN,
      ← deRhamCochainMap_apply, deRhamCochainMap_exteriorDerivative, smoothCoboundary_apply,
      Fin.sum_univ_two, deRhamCochainMap_zero_apply, deRhamCochainMap_zero_apply,
      DifferentialForm.toFunction_ofFunction]
    change (-1 : ℝ) ^ (0 : ℕ) * g ((σ.face 0).1 vertex0) +
      (-1 : ℝ) ^ (1 : ℕ) * g ((σ.face 1).1 vertex0) = _
    rw [h0, h1]
    ring
  rw [h0, h1] at ha hb'
  have h := sub_mem hb' ha
  have heq : (Pb y - Pa y) - g y - ((Pb y₀ - Pa y₀) - g y₀) =
      -((deRhamCochainMap 1 θb σ - γ σ - (Pb y - Pb y₀)) -
        (deRhamCochainMap 1 θa σ - γ σ - (Pa y - Pa y₀))) := by
    linear_combination hstokes
  rw [heq]
  exact neg_mem h

end IndexTheory.Index.PrequantizationProof

#lint- only unusedArguments simpNF checkType synTaut
