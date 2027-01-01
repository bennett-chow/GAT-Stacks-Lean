/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationSigned
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Spatial L¹ summability gives almost everywhere pointwise gap control -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Tonelli turns a sum of spatial L¹ norms into almost everywhere pointwise
absolute summability. No common pointwise dominating cost is supplied. -/
theorem timeGap_ae_summable_of_spatial_L1
    {X I : Type*} [MeasurableSpace X] [Countable I] {μ : Measure X} {f : I → X → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hsum : Summable (fun i => ∫ x, ‖f i x‖ ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun i => ‖f i x‖) := by
  have heq (i : I) : (∫⁻ x, ‖f i x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖f i x‖ ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_enorm (hf i)).symm
  have hlin : (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun i => (hf i).aestronglyMeasurable.enorm), tsum_congr heq]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum
    (fun i => (hf i).aestronglyMeasurable.enorm)) hlin] with x hx
  exact tsum_enorm_ne_top_iff_summable_norm.mp hx.ne

/-- A series with summable spatial L¹ norms has an integrable spatial sum. -/
theorem timeGap_integrable_spatial_tsum
    {X I : Type*} [MeasurableSpace X] [Countable I] {μ : Measure X} {f : I → X → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hsum : Summable (fun i => ∫ x, ‖f i x‖ ∂μ)) :
    Integrable (fun x => ∑' i, f i x) μ := by
  have heq (i : I) : (∫⁻ x, ‖f i x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖f i x‖ ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_enorm (hf i)).symm
  have hlin : (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ) < ∞ := by
    rw [lintegral_tsum (fun i => (hf i).aestronglyMeasurable.enorm), tsum_congr heq]
    exact hsum.tsum_ofReal_lt_top
  refine ⟨(AEMeasurable.tsum (fun i => (hf i).aemeasurable)).aestronglyMeasurable, ?_⟩
  apply hasFiniteIntegral_iff_enorm.mpr
  exact (lintegral_mono (fun _ => enorm_tsum_le_tsum_enorm)).trans_lt hlin

end RicciFlow.VolumeDichotomy
