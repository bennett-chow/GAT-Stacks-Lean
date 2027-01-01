/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.TimeSlabCharts

/-! # Densities originally defined only on the integration slab -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped NNReal ENNReal
namespace MeasureTheory
variable {M : Type*} [MeasurableSpace M]

/-- Extend a slab density by zero outside its original time slab. -/
def extendTimeSlabDensity (a b : ℝ) (hab : a ≤ b) (ρ : Icc a b × M → ℝ≥0) :
    ℝ × M → ℝ≥0 :=
  (Icc a b ×ˢ univ).indicator (fun z => ρ (projIcc a b hab z.1, z.2))

/-- Only measurability on the original closed slab is required. -/
theorem measurable_extendTimeSlabDensity (a b : ℝ) (hab : a ≤ b)
    (ρ : Icc a b × M → ℝ≥0) (hρ : Measurable ρ) :
    Measurable (extendTimeSlabDensity a b hab ρ) := by
  apply (hρ.comp (((continuous_projIcc (a := a) (b := b) (h := hab)).measurable.comp
    measurable_fst).prodMk measurable_snd)).indicator (measurableSet_Icc.prod MeasurableSet.univ)

omit [MeasurableSpace M] in
/-- The actual original density is unchanged at every original slab time. -/
theorem extendTimeSlabDensity_eq (a b : ℝ) (hab : a ≤ b)
    (ρ : Icc a b × M → ℝ≥0) (r : ℝ) (hr : r ∈ Icc a b) (z : M) :
    extendTimeSlabDensity a b hab ρ (r, z) = ρ (⟨r, hr⟩, z) := by
  rw [extendTimeSlabDensity, indicator_of_mem (show (r, z) ∈ Icc a b ×ˢ (univ : Set M) from
    ⟨hr, mem_univ _⟩),
    projIcc_of_mem hab hr]

/-- The exact original slice masses transfer to the measurable extension. -/
theorem extendTimeSlabDensity_mass_bound (μ : Measure M) (a b V : ℝ) (hab : a ≤ b)
    (ρ : Icc a b × M → ℝ≥0)
    (hmass : ∀ r : Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V) :
    ∀ r ∈ Icc a b, (∫⁻ z, (extendTimeSlabDensity a b hab ρ (r, z) : ℝ≥0∞) ∂μ) ≤
      ENNReal.ofReal V := by
  intro r hr
  simpa only [extendTimeSlabDensity_eq a b hab ρ r hr] using hmass ⟨r, hr⟩

/-- The fixed weighted spacetime integral is exactly its time--space
integral with the actual slice measures. Genuine integrability supplies
Fubini, and no temporal regularity of the density is needed. -/
theorem integral_spacetimeMeasure_eq_slice_integral (μ : Measure M) [SFinite μ]
    (a b : ℝ) (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (f : ℝ × M → ℝ) (hf : Integrable f (spacetimeMeasure μ a b ρ)) :
    (∫ p, f p ∂spacetimeMeasure μ a b ρ) =
      ∫ r in Icc a b, ∫ z, f (r, z) ∂μ.withDensity (fun z => (ρ (r, z) : ℝ≥0∞)) := by
  have hi : Integrable (fun p : ℝ × M => (ρ p : ℝ) * f p)
      ((volume.restrict (Icc a b)).prod μ) := by
    simpa only [spacetimeMeasure, ENNReal.coe_toReal, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hρ.coe_nnreal_ennreal
        (Eventually.of_forall fun p => ENNReal.coe_lt_top)).mp hf
  rw [spacetimeMeasure, integral_withDensity_eq_integral_toReal_smul
    hρ.coe_nnreal_ennreal (Eventually.of_forall fun p => ENNReal.coe_lt_top)]
  simp only [ENNReal.coe_toReal, smul_eq_mul]
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with r
  have hm : Measurable (fun z => (ρ (r, z) : ℝ≥0∞)) :=
    (hρ.comp (measurable_const.prodMk measurable_id)).coe_nnreal_ennreal
  simpa only [ENNReal.coe_toReal, smul_eq_mul] using
    (integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun z => ENNReal.coe_lt_top) (g := fun z => f (r, z))).symm

/-- Restricting the actual spacetime integral by a measurable time set gives
exactly the corresponding restricted iterated integral with slice measures. -/
theorem integral_restrict_spacetimeMeasure_eq_slice_integral
    (μ : Measure M) [SFinite μ] (a b : ℝ) (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (f : ℝ × M → ℝ) (hf : Integrable f (spacetimeMeasure μ a b ρ))
    (T : Set ℝ) (hT : MeasurableSet T) :
    (∫ p in T ×ˢ univ, f p ∂spacetimeMeasure μ a b ρ) =
      ∫ r in Icc a b ∩ T, ∫ z, f (r, z)
        ∂μ.withDensity (fun z => (ρ (r, z) : ℝ≥0∞)) := by
  classical
  rw [← integral_indicator (hT.prod MeasurableSet.univ)]
  rw [integral_spacetimeMeasure_eq_slice_integral μ a b ρ hρ
    ((T ×ˢ univ).indicator f) (hf.indicator (hT.prod MeasurableSet.univ))]
  let H (r : ℝ) := ∫ z, f (r, z) ∂μ.withDensity (fun z => (ρ (r, z) : ℝ≥0∞))
  have he (r : ℝ) :
      (∫ z, (T ×ˢ univ).indicator f (r, z)
        ∂μ.withDensity (fun z => (ρ (r, z) : ℝ≥0∞))) = T.indicator H r := by
    by_cases hr : r ∈ T <;> simp [Set.indicator, hr, H]
  simp_rw [he]
  rw [integral_indicator hT, Measure.restrict_restrict hT, inter_comm]

end MeasureTheory

