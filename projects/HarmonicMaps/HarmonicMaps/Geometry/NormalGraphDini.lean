/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.NormalGraphBeta
import HarmonicMaps.MeasureTheory.QuadraticDini
import HarmonicMaps.Geometry.JonesBetaRadius

/-!
# the actual graph beta function is square-Dini summable

The same local graph inclusion on one ball supplies every smaller radius.
No graph equality, lower mass, or boundary-ball containment is assumed.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local instance normalGraphDiniNormedSpace (P : Submodule ℝ E) : NormedSpace ℝ P := P.normedSpace

/-- The actual squared Jones number of a C² normal graph has a finite-scale
Dini bound, even after arbitrary ambient truncation. The radius coefficient
is integrated exactly against `dr/r`. -/
theorem lintegral_jonesBetaSq_restrict_normalGraph_le
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] (q : E)
    {g : P → Pᗮ} {U : Set P} {K M : ℝ≥0}
    (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hK : ∀ v ∈ U, ‖fderiv ℝ g v‖ ≤ K)
    (hM : ∀ v ∈ U, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M)
    {v₀ : P} (hv₀ : v₀ ∈ U) {R : ℝ} (hR : 0 < R) {T : Set E}
    (hT : T ∩ ball (q + (v₀ : E) + (g v₀ : E)) R ⊆
      (fun v : P => q + (v : E) + (g v : E)) '' U) :
    (∫⁻ s in Ioo 0 R, Measure.jonesBetaSq
      ((Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure E).restrict T)
        (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s
      ∂(volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹))) ≤
      ((1 + K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
        (Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure P) (ball 0 1) *
          ENNReal.ofReal ((M : ℝ) ^ 2 * R ^ 2 / 2) := by
  let C : ℝ≥0∞ := ((1 + K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P *
    (Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure P) (ball 0 1)
  have hh := lintegral_invDensity_le_of_quadratic_bound hR.le
    (C * ENNReal.ofReal ((M : ℝ) ^ 2))
    (fun s => Measure.jonesBetaSq
      ((Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure E).restrict T)
        (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s) (by
      intro s hs
      have hTs := (inter_subset_inter_right T (ball_subset_ball hs.2.le)).trans hT
      have hb := P.jonesBetaSq_restrict_normalGraph_le q hg hU hUc hK hM hv₀ hs.1 hTs
      simpa only [ENNReal.ofReal_mul (sq_nonneg (M : ℝ)), mul_assoc, C] using hb)
  have hc : C * ENNReal.ofReal ((M : ℝ) ^ 2) * ENNReal.ofReal (R ^ 2 / 2) =
      C * ENNReal.ofReal ((M : ℝ) ^ 2 * R ^ 2 / 2) := by
    rw [mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg (M : ℝ))]
    congr 2
    ring
  rw [hc] at hh
  exact hh

/-- Ordinary square-Dini integration for the same actual graph beta function.
Finiteness and measurability are derived from the graph estimate and the true
Jones-number definition, so conversion to a real function loses no infinity. -/
theorem integral_jonesBetaSq_restrict_normalGraph_le
    (P : Submodule ℝ E) [FiniteDimensional ℝ P] (q : E)
    {g : P → Pᗮ} {U : Set P} {K M : ℝ≥0}
    (hg : ContDiffOn ℝ 2 g U) (hU : IsOpen U) (hUc : Convex ℝ U)
    (hK : ∀ v ∈ U, ‖fderiv ℝ g v‖ ≤ K)
    (hM : ∀ v ∈ U, ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ M)
    {v₀ : P} (hv₀ : v₀ ∈ U) {R : ℝ} (hR : 0 < R) {T : Set E}
    (hT : T ∩ ball (q + (v₀ : E) + (g v₀ : E)) R ⊆
      (fun v : P => q + (v : E) + (g v : E)) '' U) :
    let F := fun s => (Measure.jonesBetaSq
      ((Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure E).restrict T)
        (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s).toReal
    let μ := volume.withDensity (fun s : ℝ => ENNReal.ofReal s⁻¹)
    IntegrableOn F (Ioo 0 R) μ ∧ (∫ s in Ioo 0 R, F s ∂μ) ≤
      (1 + (K : ℝ)) ^ Module.finrank ℝ P *
        ((Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure P)
          (ball 0 1)).toReal * (M : ℝ) ^ 2 * (R ^ 2 / 2) := by
  let H : ℝ≥0∞ := (Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) :
    Measure P) (ball 0 1)
  have hH : H ≠ ∞ := (measure_ball_lt_top
    (μ := Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ)) (x := (0 : P)) (r := 1)).ne
  let C : ℝ≥0∞ := ((1 + K : ℝ≥0) : ℝ≥0∞) ^ Module.finrank ℝ P * H *
    ENNReal.ofReal ((M : ℝ) ^ 2)
  have hC : C ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hH)
    ENNReal.ofReal_ne_top
  let F : ℝ → ℝ≥0∞ := fun s => Measure.jonesBetaSq
    ((Measure.hausdorffMeasure (Module.finrank ℝ P : ℝ) : Measure E).restrict T)
      (Module.finrank ℝ P) (q + (v₀ : E) + (g v₀ : E)) s
  have hFm : Measurable F := Measure.measurable_jonesBetaSq_radius _ _ _
  have hF (s : ℝ) (hs : s ∈ Ioo 0 R) :
      F s ≤ (C.toNNReal : ℝ≥0∞) * ENNReal.ofReal (s ^ 2) := by
    rw [ENNReal.coe_toNNReal hC]
    have hTs := (inter_subset_inter_right T (ball_subset_ball hs.2.le)).trans hT
    have hb := P.jonesBetaSq_restrict_normalGraph_le q hg hU hUc hK hM hv₀ hs.1 hTs
    simpa only [F, C, H, ENNReal.ofReal_mul (sq_nonneg (M : ℝ)), mul_assoc] using hb
  have hh := integral_invDensity_le_of_quadratic_bound hR.le C.toNNReal F hFm hF
  rw [show (C.toNNReal : ℝ) = C.toReal from rfl] at hh
  simpa only [F, C, H, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.coe_toReal, NNReal.coe_add, NNReal.coe_one,
    ENNReal.toReal_ofReal (sq_nonneg (M : ℝ))] using hh

end Submodule
