/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Function.MeasurableL2Multiplier

/-!
# Dominated convergence in the actual scalar L2 quotient

An eventual L2 envelope and almost-everywhere pointwise convergence to zero
give strong convergence, without a finite total measure assumption.
-/
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace MeasureTheory.Lp
variable {X : Type*} [MeasurableSpace X]

theorem tendsto_zero_of_dominated {μ : Measure X} (u : ℕ → Lp ℝ 2 μ)
    {B : X → ℝ} (hB : MemLp B 2 μ)
    (hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖u n x‖ ≤ B x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  have hdom : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖u n x ^ 2‖ ≤ B x ^ 2 := by
    filter_upwards [hbound] with n hn
    filter_upwards [hn] with x hx
    rw [norm_pow, Real.norm_eq_abs]
    have hpos : 0 ≤ B x := (norm_nonneg _).trans hx
    exact (sq_le_sq₀ (abs_nonneg _) hpos).mpr hx
  have hInt : Tendsto (fun n => ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Pi.pow_apply, integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (F := fun n x => u n x ^ 2) (f := fun _ : X => (0 : ℝ)) (fun x => B x ^ 2)
      (Eventually.of_forall fun n => (Lp.aestronglyMeasurable (u n)).pow 2)
      hdom hB.integrable_sq (hpoint.mono fun x hx => by
        simpa only [Pi.pow_apply, zero_pow (by decide : 2 ≠ 0)] using hx.pow 2)
  have he (n : ℕ) : ‖u n‖ ^ 2 = ∫ x, u n x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change inner ℝ (u n x) (u n x) = u n x ^ 2
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  simpa only [Function.comp_def, ← he, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hInt

end MeasureTheory.Lp
