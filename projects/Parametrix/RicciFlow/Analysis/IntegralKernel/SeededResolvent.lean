/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.WeightedSeries
import RicciFlow.Analysis.IntegralKernel.CausalResolvent
import RicciFlow.Analysis.IntegralKernel.TimeSlabCarrier

/-!
# An integrable seed through the actual causal residual resolvent

The existing factorial bound provides a common summable bound on the whole
spacetime carrier. The seed may be singular, signed, and merely integrable.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal
namespace MeasureTheory

/-- Passing an L1 seed through the actual alternating residual resolvent is
legitimate. Genuine integrability and the exact series of convolution integrals
follow from the original causal factorial bound. -/
theorem integrable_seeded_resolvent_and_hasSum
    {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (a b V : ℝ) (hV : 0 ≤ V) (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    (R : (ℝ × M) → (ℝ × M) → ℝ) (hR : Measurable (Function.uncurry R))
    (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ p q, ‖R p q‖ ≤ A)
    (hcausal : ∀ p q, p.1 ≤ q.1 → R p q = 0)
    (w : ℝ × M → ℝ) (hw : Integrable w (spacetimeMeasure μ a b ρ))
    (q : ℝ × M) (hq : a ≤ q.1) :
    Integrable (fun p => w p * leftKernelResolvent (spacetimeMeasure μ a b ρ) R p q)
      (spacetimeMeasure μ a b ρ) ∧
    HasSum (fun n => (-1 : ℝ) ^ (n + 1) *
      ∫ p, w p * leftKernelIterate (spacetimeMeasure μ a b ρ) R n p q
        ∂spacetimeMeasure μ a b ρ)
      (∫ p, w p * leftKernelResolvent (spacetimeMeasure μ a b ρ) R p q
        ∂spacetimeMeasure μ a b ρ) := by
  let ν := spacetimeMeasure μ a b ρ
  have : IsFiniteMeasure ν := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  let T := max 0 (b - a)
  let u (n : ℕ) (p : ℝ × M) := (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν R n p q
  let B (n : ℕ) := A * (A * V * T) ^ n / (n.factorial : ℝ)
  have hu (n : ℕ) : Measurable (u n) :=
    measurable_const.mul ((leftKernelIterate_measurable_norm_le ν R hR A hA hbound n).1.comp
      (measurable_id.prodMk measurable_const))
  have hB : Summable B := by
    simpa only [B, mul_div_assoc] using (Real.summable_pow_div_factorial (A * V * T)).mul_left A
  have hb (n : ℕ) : ∀ᵐ p ∂ν, ‖u n p‖ ≤ B n := by
    filter_upwards [spacetimeMeasure_ae_time_mem μ a b ρ] with p hp
    have hT : 0 ≤ T := le_max_left _ _
    have hgap : p.1 - q.1 ≤ T := (sub_le_sub hp.2 hq).trans (le_max_right _ _)
    simp only [u, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    by_cases hqp : q.1 < p.1
    · calc
        _ ≤ A ^ (n + 1) * V ^ n * (p.1 - q.1) ^ n / (n.factorial : ℝ) :=
          leftKernelIterate_norm_le_factorial μ a b V hV ρ hρ hmass R hR A hA hbound
            hcausal n p q hqp
        _ ≤ A ^ (n + 1) * V ^ n * T ^ n / (n.factorial : ℝ) := by gcongr
        _ = B n := by simp only [B, mul_pow, pow_succ]; ring
    · rw [leftKernelIterate_causal ν Prod.fst R hcausal n p q (le_of_not_gt hqp), norm_zero]
      dsimp only [B]
      positivity
  obtain ⟨hi, hs⟩ := integrable_mul_tsum_and_hasSum_integral ν w hw u hu B hB hb
  have he (n : ℕ) : (∫ p, w p * u n p ∂ν) =
      (-1 : ℝ) ^ (n + 1) * ∫ p, w p * leftKernelIterate ν R n p q ∂ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun p => by dsimp only [u]; ring)
  refine ⟨hi, ?_⟩
  simpa only [he, u, leftKernelResolvent, ν] using hs

end MeasureTheory
