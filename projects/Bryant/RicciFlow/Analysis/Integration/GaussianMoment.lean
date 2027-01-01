/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The exact Euclidean Gaussian entropy moment

Differentiate the actual Gaussian mass with an integrable dominating function
to obtain its second moment. The heat normalization gives exactly half the
real dimension, with genuine integrability and no moment hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual finite-dimensional Gaussian is integrable for each positive
coefficient, in the canonical Euclidean volume. -/
theorem integrable_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : E => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (b : ℂ)) hb 0 0
  convert h.re using 1
  ext v
  change Real.exp (-b * ‖v‖ ^ 2) =
    (Complex.exp (-↑b * ↑‖v‖ ^ 2 + 0 * ↑(inner ℝ (0 : E) v))).re
  simp [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]


/-- A quadratic weight times a positive Gaussian is genuinely integrable. -/
theorem integrable_norm_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : E => ‖v‖ ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) := by
  have hg := (integrable_gaussian (E := E) (half_pos hb)).const_mul (2 / b)
  apply hg.mono' (by fun_prop)
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hq : b / 2 * ‖v‖ ^ 2 ≤ Real.exp (b / 2 * ‖v‖ ^ 2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have h := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-b * ‖v‖ ^ 2)).le
  rw [← Real.exp_add] at h
  have hexp : b / 2 * ‖v‖ ^ 2 + -b * ‖v‖ ^ 2 = -(b / 2) * ‖v‖ ^ 2 := by ring
  rw [hexp] at h
  calc
    _ = (2 / b) * ((b / 2 * ‖v‖ ^ 2) * Real.exp (-b * ‖v‖ ^ 2)) := by
      field_simp
    _ ≤ (2 / b) * Real.exp (-(b / 2) * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h (by positivity)

/-- Differentiating the genuine Gaussian mass yields its exact quadratic
moment for every positive coefficient. -/
theorem integral_norm_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    (∫ v : E, ‖v‖ ^ 2 * Real.exp (-b * ‖v‖ ^ 2)) =
      ((Module.finrank ℝ E : ℝ) / (2 * b)) *
        (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  let F (t : ℝ) (v : E) := Real.exp (-t * ‖v‖ ^ 2)
  let F' (t : ℝ) (v : E) := -(‖v‖ ^ 2 * Real.exp (-t * ‖v‖ ^ 2))
  have hdiff (v : E) (t : ℝ) : HasDerivAt (fun s => F s v) (F' t v) t := by
    convert (((hasDerivAt_id t).neg.mul_const (‖v‖ ^ 2)).exp) using 1 <;>
      simp [F, F', mul_comm]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Ioi (b / 2)) (x₀ := b)
    (Ioi_mem_nhds (half_lt_self hb))
    (Eventually.of_forall (fun t =>
      (show Continuous (F t) by dsimp only [F]; fun_prop).aestronglyMeasurable))
    (integrable_gaussian hb)
    (show AEStronglyMeasurable (F' b) volume by dsimp only [F']; fun_prop)
    (by
      filter_upwards with v
      intro t ht
      change ‖-(‖v‖ ^ 2 * Real.exp (-t * ‖v‖ ^ 2))‖ ≤
        ‖v‖ ^ 2 * Real.exp (-(b / 2) * ‖v‖ ^ 2)
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      gcongr
      exact le_of_lt ht)
    (integrable_norm_sq_mul_gaussian (half_pos hb))
    (Eventually.of_forall (fun v t _ => hdiff v t))
  have he : (fun t => ∫ v : E, F t v) =ᶠ[𝓝 b]
      fun t => (Real.pi / t) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    filter_upwards [Ioi_mem_nhds hb] with t ht
    exact GaussianFourier.integral_rexp_neg_mul_sq_norm ht
  have hbase : Real.pi / b ≠ 0 := ne_of_gt (div_pos Real.pi_pos hb)
  have hr := ((hasDerivAt_const b Real.pi).div (hasDerivAt_id b) hb.ne').rpow_const
    (Or.inl hbase) (p := (Module.finrank ℝ E : ℝ) / 2)
  have hu := hd.2.unique (hr.congr_of_eventuallyEq he)
  simp only [F', integral_neg, id_eq, Pi.div_apply, zero_mul, mul_one, zero_sub] at hu
  have hp : (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) =
      (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) / (Real.pi / b) := by
    rw [Real.rpow_sub (div_pos Real.pi_pos hb), Real.rpow_one]
  rw [hp] at hu
  have hcoef : (-Real.pi / b ^ 2) * ((Module.finrank ℝ E : ℝ) / 2) *
      ((Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2) / (Real.pi / b)) =
      -(((Module.finrank ℝ E : ℝ) / (2 * b)) *
        (Real.pi / b) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
    field_simp
  exact neg_inj.mp (hu.trans hcoef)


/-- The normalized heat Gaussian has entropy moment exactly n/2. -/
theorem normalized_gaussian_entropy_integral :
    Integrable (fun v : E => (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) ∧
    (∫ v : E, (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) = (Module.finrank ℝ E : ℝ) / 2 := by
  have he (v : E) : ‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4) =
      (‖v‖ ^ 2 * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2)) / 4 := by
    rw [show -‖v‖ ^ 2 / 4 = -(1 / 4 : ℝ) * ‖v‖ ^ 2 by ring]
    ring
  have hi := (integrable_norm_sq_mul_gaussian (E := E) (by norm_num : 0 < (1 / 4 : ℝ))).div_const 4
  constructor
  · simpa only [he] using hi.const_mul ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  · simp_rw [he]
    rw [integral_const_mul, integral_div, integral_norm_sq_mul_gaussian (by norm_num)]
    have hbase : 0 < 4 * Real.pi := by positivity
    rw [show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring]
    have hc : (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hbase]
      simp only [neg_div, neg_add_cancel, Real.rpow_zero]
    calc
      _ = ((Module.finrank ℝ E : ℝ) / 2) *
          ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by ring
      _ = _ := by rw [hc, mul_one]

/-- The same normalized entropy moment is recovered by increasing actual
Euclidean closed-ball cutoffs. -/
theorem tendsto_normalized_gaussian_entropy_closedBall :
    Tendsto (fun R : ℝ => ∫ v : E in Metric.closedBall 0 R,
      (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))) atTop
      (𝓝 ((Module.finrank ℝ E : ℝ) / 2)) := by
  let f (v : E) := (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    (‖v‖ ^ 2 / 4 * Real.exp (-‖v‖ ^ 2 / 4))
  have hi : Integrable f := (normalized_gaussian_entropy_integral (E := E)).1
  have ht : Tendsto (fun R : ℝ => ∫ v : E, (Metric.closedBall 0 R).indicator f v)
      atTop (𝓝 (∫ v : E, f v)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun v : E => ‖f v‖)
    · exact Eventually.of_forall (fun R =>
        hi.aestronglyMeasurable.indicator measurableSet_closedBall)
    · exact Eventually.of_forall (fun R => Eventually.of_forall (fun v =>
        norm_indicator_le_norm_self _ _))
    · exact hi.norm
    · exact Eventually.of_forall (fun v => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop ‖v‖] with R hR
        exact (Set.indicator_of_mem (by simpa only [Metric.mem_closedBall, dist_zero_right]
          using hR) f).symm))
  simpa only [integral_indicator measurableSet_closedBall, f,
    (normalized_gaussian_entropy_integral (E := E)).2] using ht

end RicciFlow.Analysis.Integration
