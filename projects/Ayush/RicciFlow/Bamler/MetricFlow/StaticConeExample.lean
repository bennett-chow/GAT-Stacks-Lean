/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StaticConeSoliton
import RicciFlow.Bamler.MetricFlow.SolitonEmptyExample

/-!
# Examples of static cones

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definition 3.46
and Proposition 3.47 (p. 1159); see `StaticCone.lean` and `StaticConeSoliton.lean`.

- **Collapse cones.** Let `E` be a complete separable real normed space: a metric cone with vertex
  `0` and dilations `x ↦ λx` (for `ℝⁿ`, the cone over the round sphere). The
  instantaneous-collapse flow onto `0` has a static cone model over every time set
  (`collapseStaticConeModel`). Over soliton times:
  - it is a static cone (`isStaticCone_collapse`);
  - the conjugate heat flow `μ_t = δ₀` corresponds to `ν'_{0;·}`
    (`map_slice_collapseDiracFlow`);
  - Proposition 3.47 makes it a metric soliton (`isMetricSoliton_collapseDiracFlow`);
  - `δ₀` is the potential flow of the static cone (`coneFlow_collapse`).
- **Values.** On `ℝ` over `(-∞, 0)` the soliton slice map at `t = -4` is `x ↦ x/2`, and the model
  measures are `δ_y` at `σ = 0` and `δ₀` otherwise.
- **Least time.** Over `I = [-1, 0)` the literal potential measure `ν'_{x₀;1}` at the least time
  `-1` is not part of any static model (`one_notMem_sub_Ico`). The potential flow and the soliton
  nevertheless exist (`isMetricSoliton_collapse_Ico`).
- **(3.13) is a genuine condition.** The collapse onto `1 ∈ ℝ` is static, but its model measures
  violate (3.13) for the dilations of `ℝ` about `0` (`not_map_dilate_collapse_one`).

The Gaussian heat kernels of `ℝⁿ`, the motivating static cone, are not available as a metric flow
in this library, so they are not an example here.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal Pointwise

noncomputable section

namespace Bamler.MetricFlow

section Collapse

variable (I : Set ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The instantaneous collapse onto the vertex `0` of a real normed space has a static cone model:
the static model `ν'_{y;0} = δ_y`, `ν'_{y;τ} = δ₀` for `τ ≠ 0`, with the radial dilations
`x ↦ λx`. -/
def collapseStaticConeModel : StaticConeModel (instantCollapse I E 0) E where
  toStaticModel := instantCollapseStaticModel I E 0
  cone := RadialDilations.ofNormedSpace E
  map_dilate_measure c hc0 _ τ _ _ x := by
    have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc0.ne'
    change (if τ = 0 then Measure.dirac x else Measure.dirac (0 : E)).map (fun y => (c : ℝ) • y) =
      if (c : ℝ) ^ 2 * τ = 0 then Measure.dirac ((c : ℝ) • x) else Measure.dirac 0
    have hm : Measurable fun y : E => (c : ℝ) • y := (continuous_const_smul _).measurable
    by_cases h : τ = 0
    · simp [h, Measure.map_dirac' hm]
    · simp [h, hc, Measure.map_dirac' hm]

@[simp] theorem collapseStaticConeModel_slice (t : I) (x : E) :
    (collapseStaticConeModel I E).slice t x = x := rfl

@[simp] theorem collapseStaticConeModel_vertex : (collapseStaticConeModel I E).cone.vertex = 0 :=
  rfl

/-- Over soliton times the collapse onto the vertex is a static cone. -/
theorem isStaticCone_collapse (hI : IsSolitonTimes I) : (instantCollapse I E 0).IsStaticCone :=
  (collapseStaticConeModel I E).isStaticCone hI

omit [NormedSpace ℝ E] in
/-- The conjugate heat flow `μ_t = δ₀` of the collapse onto `0`. -/
def collapseDiracFlow : (instantCollapse I E 0).ConjugateHeatFlow where
  probability _ := (Measure.dirac (0 : E)).toProbabilityMeasure
  reproduction s t _ := by
    change Measure.dirac (0 : E) = collapseKernel I E 0 s t ∘ₘ Measure.dirac 0
    unfold collapseKernel
    split_ifs <;> simp

omit [NormedSpace ℝ E] in
@[simp] theorem collapseDiracFlow_probability (t : I) :
    ((collapseDiracFlow I E).probability t : Measure E) = Measure.dirac 0 := rfl

/-- The flow `δ₀` corresponds to the model measures `ν'_{0;·}` at the vertex: the hypothesis of
journal Proposition 3.47. -/
theorem map_slice_collapseDiracFlow (t : I) (h : -(t : ℝ) ∈ I - I) :
    ((collapseDiracFlow I E).probability t : Measure E).map
        ((collapseStaticConeModel I E).slice t) =
      (collapseStaticConeModel I E).measure (-t) h (collapseStaticConeModel I E).cone.vertex := by
  change (Measure.dirac (0 : E)).map (IsometryEquiv.refl E) =
    if -(t : ℝ) = 0 then Measure.dirac 0 else Measure.dirac 0
  rw [ite_self, Measure.map_dirac' (IsometryEquiv.refl E).continuous.measurable]
  rfl

/-- **Journal Proposition 3.47, instance**: over soliton times the collapse onto the vertex, with
the potential flow `δ₀`, is a metric soliton. -/
theorem isMetricSoliton_collapseDiracFlow (hI : IsSolitonTimes I) :
    (instantCollapse I E 0).IsMetricSoliton (collapseDiracFlow I E) :=
  (collapseStaticConeModel I E).isMetricSoliton_of_map_slice hI _
    (map_slice_collapseDiracFlow I E)

/-- The potential flow of the collapse cone is `δ₀`, at every time. -/
theorem coneFlow_collapse (hI : IsSolitonTimes I) :
    (collapseStaticConeModel I E).coneFlow hI = collapseDiracFlow I E :=
  ((collapseStaticConeModel I E).eq_coneFlow hI _ (map_slice_collapseDiracFlow I E)).symm

/-- The extended model kernel of the collapse cone: `ν̃'_{y;0} = δ_y` and `ν̃'_{y;τ} = δ₀` for
`τ > 0`. -/
theorem collapse_coneKernel (hI : IsSolitonTimes I) (τ : ℝ) (hτ : 0 ≤ τ) (y : E) :
    (collapseStaticConeModel I E).coneKernel hI τ hτ y =
      if τ = 0 then Measure.dirac y else Measure.dirac 0 := by
  have hc := hI.coneScale_pos hτ
  have hc' : (hI.coneScale hτ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc.ne'
  rw [(collapseStaticConeModel I E).coneKernel_apply_of_scale hI hτ hc
    (hI.sq_coneScale_mul_mem_sub hτ) rfl]
  change (if (hI.coneScale hτ : ℝ) ^ 2 * τ = 0 then
      Measure.dirac ((hI.coneScale hτ : ℝ) • y) else Measure.dirac (0 : E)).map
      (fun z => (((hI.coneScale hτ)⁻¹ : ℝ≥0) : ℝ) • z) = _
  have hm : Measurable fun z : E => (((hI.coneScale hτ)⁻¹ : ℝ≥0) : ℝ) • z :=
    (continuous_const_smul _).measurable
  by_cases h : τ = 0
  · subst h
    simp only [mul_zero, ↓reduceIte]
    rw [Measure.map_dirac' hm, smul_smul, NNReal.coe_inv, inv_mul_cancel₀ hc', one_smul]
  · have hne : (hI.coneScale hτ : ℝ) ^ 2 * τ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc') h
    simp only [hne, h, ↓reduceIte]
    rw [Measure.map_dirac' hm, smul_zero]

end Collapse

/-! ### Concrete values on `ℝ` -/

/-- The collapse of `ℝ` onto `0` over `(-∞, 0)` is a static cone and a metric soliton. -/
example : (instantCollapse (Iio (0 : ℝ)) ℝ 0).IsStaticCone :=
  isStaticCone_collapse _ ℝ isSolitonTimes_Iio

example : (instantCollapse (Iio (0 : ℝ)) ℝ 0).IsMetricSoliton (collapseDiracFlow _ ℝ) :=
  isMetricSoliton_collapseDiracFlow _ ℝ isSolitonTimes_Iio

/-- `√|-4| = 2`. -/
theorem solitonScale_neg_four : solitonScale (-4) = 2 := by
  unfold solitonScale
  rw [show -(-4 : ℝ) = 2 ^ 2 by norm_num, Real.toNNReal_pow (by norm_num)]
  simp

/-- Nonunit scale: at `t = -4` the soliton slice map of the collapse cone on `ℝ` is `x ↦ x / 2`. -/
example :
    ((collapseStaticConeModel (Iio (0 : ℝ)) ℝ).solitonModel isSolitonTimes_Iio).phi
      ⟨-4, by norm_num⟩ 6 = 3 := by
  rw [StaticConeModel.solitonModel_phi]
  change (((solitonScale (-4))⁻¹ : ℝ≥0) : ℝ) • (6 : ℝ) = 3
  rw [solitonScale_neg_four]
  norm_num

/-- The soliton model measures of the collapse cone on `ℝ`: `ν''_{y;0} = δ_y` and
`ν''_{y;σ} = δ₀` for `σ > 0`. -/
example (σ : ℝ) (hσ : 0 ≤ σ) (y : ℝ) :
    (((collapseStaticConeModel (Iio (0 : ℝ)) ℝ).solitonModel isSolitonTimes_Iio).measure σ hσ y :
      Measure ℝ) = if σ = 0 then Measure.dirac y else Measure.dirac 0 := by
  rw [StaticConeModel.solitonModel_measure, collapse_coneKernel]
  have hm : Measurable fun z : ℝ => ((expScale σ : ℝ≥0) : ℝ) • z :=
    (continuous_const_smul _).measurable
  have he : exp σ - 1 = 0 ↔ σ = 0 := by
    rw [sub_eq_zero, exp_eq_one_iff]
  change (if exp σ - 1 = 0 then Measure.dirac y else Measure.dirac 0).map
    (fun z : ℝ => ((expScale σ : ℝ≥0) : ℝ) • z) = _
  by_cases h : σ = 0
  · subst h
    simp only [exp_zero, sub_self, ↓reduceIte]
    rw [Measure.map_dirac' hm, coe_expScale, neg_zero, zero_div, exp_zero, one_smul]
  · simp only [he, h, ↓reduceIte]
    rw [Measure.map_dirac' hm, smul_zero]

/-! ### The least time -/

/-- The half-open interval `[-1, 0)`, which has a least time, is a soliton time set. -/
theorem isSolitonTimes_Ico : IsSolitonTimes (Ico (-1 : ℝ) 0) :=
  ⟨ordConnected_Ico, isLUB_Ico (by norm_num), fun h => lt_irrefl (0 : ℝ) h.2⟩

/-- **The literal potential measure is missing at a least time.** Over `I = [-1, 0)` the elapsed
time `1` from the least time `-1` to `0` is not a time difference, so no static model over `I`
has a measure `ν'_{x₀;1}`. -/
theorem one_notMem_sub_Ico : (1 : ℝ) ∉ Ico (-1 : ℝ) 0 - Ico (-1 : ℝ) 0 := by
  rintro ⟨a, ⟨-, ha⟩, b, ⟨hb, -⟩, hab⟩
  simp only at hab
  linarith

/-- The same, through the characterization of `IsSolitonTimes.neg_mem_sub_iff`. -/
example : -(-1 : ℝ) ∉ Ico (-1 : ℝ) 0 - Ico (-1 : ℝ) 0 := by
  rw [isSolitonTimes_Ico.neg_mem_sub_iff (by norm_num)]
  rintro ⟨s, ⟨hs, -⟩, hs'⟩
  linarith

/-- Over `[-1, 0)` the collapse cone on `ℝ` is still a metric soliton; its potential flow is `δ₀`
also at the least time `-1`. -/
theorem isMetricSoliton_collapse_Ico :
    (instantCollapse (Ico (-1 : ℝ) 0) ℝ 0).IsMetricSoliton
      ((collapseStaticConeModel _ ℝ).coneFlow isSolitonTimes_Ico) :=
  (collapseStaticConeModel _ ℝ).isMetricSoliton_coneFlow isSolitonTimes_Ico

example :
    (((collapseStaticConeModel (Ico (-1 : ℝ) 0) ℝ).coneFlow isSolitonTimes_Ico).probability
      ⟨-1, by norm_num⟩ : Measure ℝ) = Measure.dirac 0 := by
  rw [coneFlow_collapse]
  rfl

/-! ### Display (3.13) is a genuine condition -/

/-- The collapse of `ℝ` onto `1` is static, but its model measures violate (3.13) for the radial
dilations of `ℝ` about `0`: at `λ = 1/2`, `(ψ_{1/2})_* δ₁ = δ_{1/2} ≠ δ₁`. -/
theorem not_map_dilate_collapse_one :
    ¬ ∀ (c : ℝ≥0), 0 < c → c ≤ 1 → ∀ (τ : ℝ) (hτ : τ ∈ Iio (0 : ℝ) - Iio 0)
      (hcτ : (c : ℝ) ^ 2 * τ ∈ Iio (0 : ℝ) - Iio 0) (x : ℝ),
      ((instantCollapseStaticModel (Iio 0) ℝ 1).measure τ hτ x : Measure ℝ).map
          ((RadialDilations.ofNormedSpace ℝ).dilate c) =
        (instantCollapseStaticModel (Iio 0) ℝ 1).measure ((c : ℝ) ^ 2 * τ) hcτ
          ((RadialDilations.ofNormedSpace ℝ).dilate c x) := by
  intro h
  have h1 : (1 : ℝ) ∈ Iio (0 : ℝ) - Iio 0 := ⟨-1, by norm_num, -2, by norm_num, by norm_num⟩
  have h2 : (((1 / 2 : ℝ≥0) : ℝ)) ^ 2 * 1 ∈ Iio (0 : ℝ) - Iio 0 :=
    ⟨-1 / 4, by norm_num, -1 / 2, by norm_num, by norm_num⟩
  have h3 := h (1 / 2) (by norm_num) (by norm_num) 1 h1 h2 0
  change (if (1 : ℝ) = 0 then Measure.dirac 0 else Measure.dirac (1 : ℝ)).map
      (fun y : ℝ => (((1 / 2 : ℝ≥0)) : ℝ) • y) =
    if (((1 / 2 : ℝ≥0)) : ℝ) ^ 2 * 1 = 0 then Measure.dirac _ else Measure.dirac (1 : ℝ) at h3
  have hm : Measurable fun y : ℝ => (((1 / 2 : ℝ≥0)) : ℝ) • y :=
    (continuous_const_smul _).measurable
  have hne : (((1 / 2 : ℝ≥0)) : ℝ) ^ 2 * 1 ≠ 0 := by norm_num
  simp only [one_ne_zero, hne, ↓reduceIte] at h3
  rw [Measure.map_dirac' hm] at h3
  have h4 := congrArg (fun m : Measure ℝ => m {1}) h3
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)] at h4

end Bamler.MetricFlow
