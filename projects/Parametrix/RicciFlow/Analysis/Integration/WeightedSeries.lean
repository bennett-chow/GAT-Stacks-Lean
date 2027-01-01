/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Integrating a bounded summable series against an L1 weight

The weight can be signed and unbounded. Summable uniform bounds on the series
supply genuine integrability of its weighted sum and justify interchange.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace MeasureTheory

/-- An integrable scalar weight may be moved through a measurable series with
summable almost-everywhere norm bounds. Integrability of the weighted
sum is proved before the exact integral-series identity. -/
theorem integrable_mul_tsum_and_hasSum_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (hw : Integrable w μ) (u : ℕ → X → ℝ)
    (hu : ∀ n, Measurable (u n)) (b : ℕ → ℝ)
    (hs : Summable b) (hbound : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ≤ b n) :
    Integrable (fun x => w x * ∑' n, u n x) μ ∧
    HasSum (fun n => ∫ x, w x * u n x ∂μ) (∫ x, w x * ∑' n, u n x ∂μ) := by
  have hnorm : ∀ᵐ x ∂μ, Summable (fun n => ‖u n x‖) ∧
      ‖∑' n, u n x‖ ≤ ∑' n, b n := by
    filter_upwards [ae_all_iff.mpr hbound] with x hx
    have hsn : Summable (fun n => ‖u n x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hx hs
    exact ⟨hsn, (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hx hs)⟩
  have hi : Integrable (fun x => w x * ∑' n, u n x) μ := by
    apply (hw.norm.mul_const (∑' n, b n)).mono'
      (hw.aestronglyMeasurable.mul (Measurable.tsum hu).aestronglyMeasurable)
    filter_upwards [hnorm] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left hx.2 (norm_nonneg _)
  refine ⟨hi, ?_⟩
  apply hasSum_integral_of_dominated_convergence (fun n x => ‖w x‖ * b n)
    (fun n => hw.aestronglyMeasurable.mul (hu n).aestronglyMeasurable)
  · intro n
    filter_upwards [hbound n] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  · exact Eventually.of_forall (fun x => hs.mul_left ‖w x‖)
  · simpa only [tsum_mul_left] using hw.norm.mul_const (∑' n, b n)
  · filter_upwards [hnorm] with x hx
    exact hx.1.of_norm.hasSum.mul_left (w x)

end MeasureTheory
