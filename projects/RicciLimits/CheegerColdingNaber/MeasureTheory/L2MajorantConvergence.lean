/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.L2Norm
import Mathlib.Analysis.Real.Sqrt

/-! Strong convergence from ordered L2 majorants and convergence of norms. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace MeasureTheory.Lp
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Removing a nonnegative part from a nonnegative L2 majorant controls the
squared distance by the loss in squared norm. -/
theorem norm_sub_sq_le_norm_sq_sub_of_nonneg_le {a b : Lp ℝ 2 μ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hab : ∀ᵐ x ∂μ, a x ≤ b x) :
    ‖b - a‖ ^ 2 ≤ ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
  rw [norm_sq_eq_integral_sq, norm_sq_eq_integral_sq, norm_sq_eq_integral_sq,
    ← integral_sub (Lp.memLp b).integrable_sq (Lp.memLp a).integrable_sq]
  apply integral_mono_ae (Lp.memLp (b - a)).integrable_sq
    ((Lp.memLp b).integrable_sq.sub (Lp.memLp a).integrable_sq)
  filter_upwards [ha, hab, Lp.coeFn_sub b a] with x h1 h2 h3
  change (b - a) x ^ 2 ≤ b x ^ 2 - a x ^ 2
  rw [h3]
  change (b x - a x) ^ 2 ≤ b x ^ 2 - a x ^ 2
  nlinarith [mul_nonneg h1 (sub_nonneg.mpr h2)]

/-- If ordered nonnegative L2 functions approach the norm of the strong limit
of their majorants, the functions themselves approach that same strong limit. -/
theorem tendsto_of_nonneg_majorants {a b : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ}
    (ha : ∀ n, ∀ᵐ x ∂μ, 0 ≤ a n x) (hab : ∀ n, ∀ᵐ x ∂μ, a n x ≤ b n x)
    (hb : Tendsto b atTop (𝓝 g))
    (hna : Tendsto (fun n => ‖a n‖) atTop (𝓝 ‖g‖)) :
    Tendsto a atTop (𝓝 g) := by
  have hs : Tendsto (fun n => ‖b n - a n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n =>
      norm_sub_sq_le_norm_sq_sub_of_nonneg_le (ha n) (hab n))
    simpa only [sub_self, Function.comp_def] using
      (((continuous_norm.tendsto g).comp hb).pow 2).sub (hna.pow 2)
  have hn : Tendsto (fun n => ‖b n - a n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have hd : Tendsto (fun n => b n - a n) atTop (𝓝 (0 : Lp ℝ 2 μ)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have ht := hb.sub hd
  simpa only [sub_sub_cancel, sub_zero] using ht
end MeasureTheory.Lp
