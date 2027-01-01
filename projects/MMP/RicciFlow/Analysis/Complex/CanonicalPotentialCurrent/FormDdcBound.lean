/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable Helper1, Claude-assisted)
-/
/-
UNIT L4s — the R11 support estimate `chartPullback_castForm_formDdc_le` (parent assignment), with
exactly the type used by L4r `output2a_estimate`. Proposed module
`RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDdcBound`, imported by L4r
`CurrentLinear`. Upstream names are used by name only: `J₀`, `J₀_J₀`, `chartPullback_jPullback`
(JPullback) and `compCLM_extDeriv_compCLM` (FormDc). No J-pullback, dᶜ or cast identity is proved
here.

STATUS: elaborated in the final run. No `sorry`, `admit`, `axiom`, `native_decide` or placeholder
proof, and no hypothesis containing its conclusion.
-/
import RicciFlow.Analysis.Complex.CanonicalPotentialCurrent.FormDc

/-!
# The chart bound for `ddᶜ` (R11)

In a holomorphic chart `c`, write `β = chartPullback c η` and `J₀ = i·`. On the open chart target,
`chartPullback c (dᶜη) = R ∘ Dβ` for the constant operator
`R f = ((-1)^(m+1)/2) • (-1)^m • alt (f ∘ J₀)`, hence `chartPullback c (ddᶜη) z = alt (R ∘ D²β z)`
and `‖chartPullback c (ddᶜη) z‖ ≤ (m + 2) ‖R‖ ‖D²β z‖`. A degree cast does not increase the norm.
The constant is uniform on the whole chart target; compactness of `S` is not needed.

## Main results

* `chartPullback_smul`: the chart pullback commutes with real scalars.
* `norm_chartPullback_castForm_le`: a degree cast does not increase the chart-pullback norm.
* `chartPullback_castForm_formDdc_le` (R11).
-/

noncomputable section

open Set Filter Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative chartPullback)

universe uE uM

-- Only the binders these lemmas use (`unusedSectionVars`).
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] ComplexManifold.realIsManifold

attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

/-- The chart pullback commutes with real scalars. -/
theorem chartPullback_smul {k : ℕ} (c : OpenPartialHomeomorph M E) (r : ℝ) (α : Form E M k)
    (z : E) : chartPullback c (r • α) z = r • chartPullback c α z := by
  ext v
  rfl

/-- A degree cast does not increase the norm of a chart pullback. -/
theorem norm_chartPullback_castForm_le {k N : ℕ} (h : k = N) (α : Form E M k)
    (c : OpenPartialHomeomorph M E) (z : E) :
    ‖chartPullback c (castForm h α) z‖ ≤ ‖chartPullback c α z‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv : chartPullback c (castForm h α) z v = chartPullback c α z (v ∘ finCongr h) := rfl
  rw [hv]
  calc ‖chartPullback c α z (v ∘ finCongr h)‖
      ≤ ‖chartPullback c α z‖ * ∏ i, ‖(v ∘ finCongr h) i‖ := (chartPullback c α z).le_opNorm _
    _ = ‖chartPullback c α z‖ * ∏ i, ‖v i‖ :=
        congrArg (fun t => ‖chartPullback c α z‖ * t)
          (Equiv.prod_comp (finCongr h) fun i => ‖v i‖)

/-- R11: on a compact subset of a holomorphic chart target, the chart pullback of `ddᶜη` (cast to
degree `N`) is bounded by a constant times the order-≤2 jet of the chart pullback of `η`. -/
theorem chartPullback_castForm_formDdc_le (hJ : JPullbackSmoothStatement (E := E) (M := M))
    {m N : ℕ} (h : m + 2 = N) {c : OpenPartialHomeomorph M E}
    (hc : c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M) {S : Set E} (_hS : IsCompact S)
    (hSt : S ⊆ c.target) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (η : Form E M m), ∀ z ∈ S,
      ‖chartPullback c (castForm h (formDdc hJ η)) z‖ ≤
        Λ * ∑ j ∈ Finset.range 3, ‖iteratedFDerivWithin ℝ j (chartPullback c η) c.target z‖ := by
  have hcR := ComplexManifold.maximalAtlas_real hc
  have he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_of_mem_maximalAtlas hcR
  have hes : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hcR
  -- `P f = f ∘ J₀`, `Q = alt ∘ P`, and the constant-coefficient operator `R` of `dᶜ` in the chart.
  let P : (E →L[ℝ] E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [⋀^Fin m]→L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E E (E [⋀^Fin m]→L[ℝ] ℝ)).flip (J₀ E)
  let Q : (E →L[ℝ] E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).comp P
  let R : (E →L[ℝ] E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
    ((-1 : ℝ) ^ (m + 1) / 2) • ((-1 : ℝ) ^ m • Q)
  have hQ : ∀ f : E →L[ℝ] E [⋀^Fin m]→L[ℝ] ℝ,
      ContinuousAlternatingMap.alternatizeUncurryFin (f.comp (J₀ E)) = Q f := by
    intro f
    simp [Q, P]
  refine ⟨(((m + 1 : ℕ) : ℝ) + 1) * ‖R‖, mul_nonneg (by positivity) (norm_nonneg _),
    fun η z hz => ?_⟩
  have hzt : z ∈ c.target := hSt hz
  -- On the chart target, the chart pullback of `dᶜη` is `R` applied to `D(chartPullback c η)`.
  have hF : ∀ y ∈ c.target,
      chartPullback c (formDc hJ η) y = R (fderiv ℝ (chartPullback c η) y) := by
    intro y hy
    change chartPullback c (formDc hJ η) y =
      ((-1 : ℝ) ^ (m + 1) / 2) • ((-1 : ℝ) ^ m • Q (fderiv ℝ (chartPullback c η) y))
    have hβy : DifferentiableAt ℝ (chartPullback c η) y :=
      ((DifferentialForm.contDiffOn_chartPullback c hes η).contDiffAt
        (c.open_target.mem_nhds hy)).differentiableAt (by simp)
    have e1 : chartPullback c (formDc hJ η) y = ((-1 : ℝ) ^ (m + 1) / 2) •
        chartPullback c (jPullback hJ (exteriorDerivative (jPullback hJ η))) y :=
      chartPullback_smul c ((-1 : ℝ) ^ (m + 1) / 2)
        (jPullback hJ (exteriorDerivative (jPullback hJ η))) y
    have e2 := chartPullback_jPullback hJ hc (exteriorDerivative (jPullback hJ η)) hy
    have e3 := DifferentialForm.chartPullback_exteriorDerivative c he hes (jPullback hJ η) hy
    have e4 : _root_.extDeriv (chartPullback c (jPullback hJ η)) y =
        _root_.extDeriv (fun w => (chartPullback c η w).compContinuousLinearMap (J₀ E)) y := by
      apply Filter.EventuallyEq.extDeriv_eq
      filter_upwards [c.open_target.mem_nhds hy] with w hw
      exact chartPullback_jPullback hJ hc η hw
    have e5 := compCLM_extDeriv_compCLM (J₀ E) J₀_J₀ hβy
    rw [e1, e2, e3, e4, e5, hQ]
  have hβz : ContDiffAt ℝ ∞ (chartPullback c η) z :=
    (DifferentialForm.contDiffOn_chartPullback c hes η).contDiffAt (c.open_target.mem_nhds hzt)
  have hdf : DifferentiableAt ℝ (fderiv ℝ (chartPullback c η)) z :=
    (hβz.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hDR : fderiv ℝ (fun y => R (fderiv ℝ (chartPullback c η) y)) z =
      R.comp (fderiv ℝ (fderiv ℝ (chartPullback c η)) z) :=
    (R.hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
  have hext : _root_.extDeriv (chartPullback c (formDc hJ η)) z =
      _root_.extDeriv (fun y => R (fderiv ℝ (chartPullback c η) y)) z := by
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [c.open_target.mem_nhds hzt] with y hy
    exact hF y hy
  have e6 : chartPullback c (formDdc hJ η) z =
      _root_.extDeriv (chartPullback c (formDc hJ η)) z :=
    DifferentialForm.chartPullback_exteriorDerivative c he hes (formDc hJ η) hzt
  -- `chartPullback c (ddᶜη) z = alt (R ∘ D²(chartPullback c η) z)`.
  have hDdc : chartPullback c (formDdc hJ η) z =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (R.comp (fderiv ℝ (fderiv ℝ (chartPullback c η)) z)) := by
    rw [e6, hext, _root_.extDeriv, hDR]
  -- `‖D²β z‖` is the `j = 2` term of the jet sum (the chart target is open).
  have hB : ‖fderiv ℝ (fderiv ℝ (chartPullback c η)) z‖ ≤
      ∑ j ∈ Finset.range 3, ‖iteratedFDerivWithin ℝ j (chartPullback c η) c.target z‖ := by
    have h2 : ‖iteratedFDerivWithin ℝ 2 (chartPullback c η) c.target z‖ ≤
        ∑ j ∈ Finset.range 3, ‖iteratedFDerivWithin ℝ j (chartPullback c η) c.target z‖ :=
      Finset.single_le_sum
        (f := fun j => ‖iteratedFDerivWithin ℝ j (chartPullback c η) c.target z‖)
        (fun j _ => norm_nonneg _) (by simp)
    have h3 : ‖iteratedFDerivWithin ℝ 2 (chartPullback c η) c.target z‖ =
        ‖fderiv ℝ (fderiv ℝ (chartPullback c η)) z‖ := by
      rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := chartPullback c η) 2 c.open_target
        hzt]
      exact (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := chartPullback c η) (x := z)
        (n := 1)).symm.trans
          (norm_iteratedFDeriv_one (𝕜 := ℝ) (x := z) (fderiv ℝ (chartPullback c η)))
    exact h3.symm.le.trans h2
  calc ‖chartPullback c (castForm h (formDdc hJ η)) z‖
      ≤ ‖chartPullback c (formDdc hJ η) z‖ := norm_chartPullback_castForm_le h _ c z
    _ = ‖ContinuousAlternatingMap.alternatizeUncurryFin
          (R.comp (fderiv ℝ (fderiv ℝ (chartPullback c η)) z))‖ :=
        congrArg (fun x => ‖x‖) hDdc
    _ ≤ (((m + 1 : ℕ) : ℝ) + 1) * ‖R.comp (fderiv ℝ (fderiv ℝ (chartPullback c η)) z)‖ :=
        ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _
    _ ≤ (((m + 1 : ℕ) : ℝ) + 1) * (‖R‖ * ‖fderiv ℝ (fderiv ℝ (chartPullback c η)) z‖) :=
        mul_le_mul_of_nonneg_left (R.opNorm_comp_le _) (by positivity)
    _ ≤ (((m + 1 : ℕ) : ℝ) + 1) * (‖R‖ *
          ∑ j ∈ Finset.range 3, ‖iteratedFDerivWithin ℝ j (chartPullback c η) c.target z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (norm_nonneg R)) (by positivity)
    _ = (((m + 1 : ℕ) : ℝ) + 1) * ‖R‖ *
          ∑ j ∈ Finset.range 3, ‖iteratedFDerivWithin ℝ j (chartPullback c η) c.target z‖ :=
        (mul_assoc _ _ _).symm

end ComplexManifold.PotentialCurrent
