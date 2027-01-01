/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # The Gaussian loss is sublinear

Let `p` be a signed loss on a measure space and `f` a potential, measurable up to a null
set and nonnegative almost everywhere. The Gaussian loss at scale `T > 0` is
`P(T) = ∫ p · exp(-f/T) dμ`. We assume only that the weighted cost `w = p / (1 + f)` is
integrable; `p` itself need not be integrable, and `μ` may be infinite. The factorization
below uses `f ≥ 0` a.e. (so that `1 + f ≠ 0`) and the measurability of `f`.

The key estimate is `0 ≤ (1 + s) exp(-s/T) ≤ max(1, T)` for `s ≥ 0`. Writing
`p · exp(-f/T) = w · (1 + f) exp(-f/T)` gives `|p · exp(-f/T)| ≤ max(1, T) |w|`, so `P(T)`
is a genuine integral at every positive scale (Lean would otherwise assign the value zero).

**Why the factor `1/T` is decisive.** The weighted cost alone need not give a single
integrable majorant before normalization. Indeed, any such majorant would dominate `|p|`
almost everywhere by passing to the limit along integer scales, and `p` need not be
integrable. After dividing by `T` we can use `|w|` for every `T ≥ 1`, while each normalized
integrand `p(x) exp(-f(x)/T) / T` tends to zero pointwise. Dominated convergence then gives
`P(T)/T → 0`.

For example, on `ℕ` with counting measure, `p = 1` and `f(n) = (n+1)² - 1`, the cost
`∑ 1/(n+1)²` is finite while the unweighted mass `∑ 1` is infinite. Here `P(T)` grows
like `√T` (a Gaussian sum of width `√T`), which is unbounded yet `o(T)`.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Filter
open scoped Topology

universe u

/-- For `s ≥ 0` and `T > 0`, `(1 + s) exp(-s/T) ≤ max(1, T)`. -/
private lemma one_add_mul_exp_neg_div_le {s T : ℝ} (hs : 0 ≤ s) (hT : 0 < T) :
    (1 + s) * Real.exp (-(s / T)) ≤ max 1 T := by
  have hm1 : 1 ≤ max 1 T := le_max_left _ _
  have hmT : T ≤ max 1 T := le_max_right _ _
  have h1 : 1 + s ≤ max 1 T * (1 + s / T) := by
    have : s ≤ max 1 T * (s / T) := by
      rw [← mul_div_assoc, le_div_iff₀ hT]
      nlinarith
    nlinarith
  have h2 : 1 + s / T ≤ Real.exp (s / T) := by
    have := Real.add_one_le_exp (s / T)
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  calc 1 + s ≤ max 1 T * (1 + s / T) := h1
    _ ≤ max 1 T * Real.exp (s / T) := by gcongr

/-- If `f` is measurable up to a null set and nonnegative almost everywhere, and the
weighted cost `p / (1 + f)` is integrable, then
the Gaussian loss `∫ p · exp(-f/T) dμ` is a genuine integral at every scale `T > 0`, and it
is sublinear: divided by `T` it tends to zero as `T → ∞`. The loss `p` may be signed and
the measure arbitrary. -/
theorem gaussian_loss_sublinear {M : Type u} [MeasurableSpace M] (μ : Measure M)
    (f p : M → ℝ) (hf : AEMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hw : Integrable (fun x => p x / (1 + f x)) μ) :
    (∀ T : ℝ, 0 < T → Integrable (fun x => p x * Real.exp (-(f x / T))) μ) ∧
    Tendsto (fun T : ℝ => (∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T) atTop (𝓝 0) := by
  set w : M → ℝ := fun x => p x / (1 + f x) with hwdef
  -- Factor the integrand through the weighted cost `w`, where `1 + f > 0`.
  have hfac : ∀ T : ℝ, (fun x => w x * ((1 + f x) * Real.exp (-(f x / T)))) =ᵐ[μ]
      fun x => p x * Real.exp (-(f x / T)) := by
    intro T
    filter_upwards [hf0] with x hx
    have : (1 + f x) ≠ 0 := by positivity
    simp only [hwdef]
    field_simp
  -- The integrand is dominated by `max(1, T) |w|`.
  have hbound : ∀ T : ℝ, 0 < T →
      ∀ᵐ x ∂μ, ‖p x * Real.exp (-(f x / T))‖ ≤ max 1 T * ‖w x‖ := by
    intro T hT
    filter_upwards [hfac T, hf0] with x hx h0
    rw [← hx, norm_mul, mul_comm]
    gcongr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact one_add_mul_exp_neg_div_le h0 hT
  have hint : ∀ T : ℝ, 0 < T → Integrable (fun x => p x * Real.exp (-(f x / T))) μ := by
    intro T hT
    have hmeas : AEStronglyMeasurable
        (fun x => w x * ((1 + f x) * Real.exp (-(f x / T)))) μ :=
      hw.aestronglyMeasurable.mul
        ((aemeasurable_const.add hf).mul (hf.div_const T).neg.exp).aestronglyMeasurable
    exact Integrable.mono' (hw.norm.const_mul (max 1 T)) (hmeas.congr (hfac T)) (hbound T hT)
  refine ⟨hint, ?_⟩
  -- After division by `T ≥ 1`, the single function `|w|` dominates at every scale.
  have hlim : Tendsto (fun T : ℝ => ∫ x, p x * Real.exp (-(f x / T)) / T ∂μ) atTop
      (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖w x‖) ?_ ?_ hw.norm ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      exact ((hint T hT).div_const T).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with T hT
      have hT0 : 0 < T := by linarith
      filter_upwards [hbound T hT0] with x hx
      rw [norm_div, Real.norm_of_nonneg hT0.le, div_le_iff₀ hT0]
      calc _ ≤ max 1 T * ‖w x‖ := hx
        _ = ‖w x‖ * T := by rw [max_eq_right hT, mul_comm]
    · refine Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun T : ℝ => f x / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun T : ℝ => p x * Real.exp (-(f x / T))) atTop
          (𝓝 (p x * Real.exp (-0))) :=
        tendsto_const_nhds.mul h1.neg.rexp
      simpa using h2.div_atTop tendsto_id
  simpa [integral_div] using hlim

end RicciFlow.Geometry.QuadraticDensity
