/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two Gaussian overlap integrals

These are the scalar profiles obtained at a midpoint between two lifts.
We compute both integrals, including boundary terms and the removal of
Gaussian damping. Localization on the cover is a separate written proof.
-/

noncomputable section

namespace RicciFlow.Bamler.CoverLoss

open Filter MeasureTheory Real
open scoped Topology

/-- Integrate a continuous nonnegative derivative between two ends of the line. -/
-- BEGIN READER total_increase
theorem total_increase {f F : ℝ → ℝ} (hc : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hd : ∀ x, HasDerivAt F (f x) x) {a b : ℝ}
    (ha : Tendsto F atBot (𝓝 a)) (hb : Tendsto F atTop (𝓝 b)) :
    Integrable f ∧ (∫ u, f u) = b - a := by
  have hi : Integrable f := by
    refine (aecover_Ioc (μ := volume) (tendsto_neg_atTop_atBot (G := ℝ))
      tendsto_id).integrable_of_integral_tendsto_of_nonneg_ae (b - a)
      (fun _ ↦ hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall hp) ?_
    refine (hb.sub (ha.comp tendsto_neg_atTop_atBot)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    change F x - F (-x) = ∫ u in Set.Ioc (-x) x, f u
    rw [← intervalIntegral.integral_of_le (neg_le_self hx)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hd y) (hc.intervalIntegrable _ _)).symm
  exact ⟨hi, integral_of_hasDerivAt_of_tendsto hd hi ha hb⟩
-- END READER total_increase

/-- The Fisher overlap, also written as the hyperbolic secant. -/
def fisher (u : ℝ) : ℝ := 2 * exp u / (1 + (exp u) ^ 2)

/-- The amount by which the log density increases, weighted by the first sheet. -/
def entropy (u : ℝ) : ℝ := exp (-u) * log (1 + (exp u) ^ 2)

/-- Primitive of the overlap in the quadratic loss. -/
-- BEGIN READER fisher_deriv
theorem fisher_deriv (u : ℝ) :
    HasDerivAt (fun x ↦ 2 * arctan (exp x)) (fisher u) u := by
  convert ((hasDerivAt_arctan' (exp u)).comp u (hasDerivAt_exp u)).const_mul 2 using 1
  · rfl
  unfold fisher
  ring
-- END READER fisher_deriv

/-- Integrating the logarithmic overlap costs one extra boundary term. -/
-- BEGIN READER entropy_deriv
theorem entropy_deriv (u : ℝ) :
    HasDerivAt (fun x ↦ 2 * arctan (exp x) - entropy x) (entropy u) u := by
  have h := (((hasDerivAt_exp u).pow 2).const_add 1).log (by dsimp; positivity)
  have k := ((hasDerivAt_id' u).neg.exp).mul h
  convert (fisher_deriv u).sub k using 1
  · rfl
  simp only [entropy, fisher, Pi.neg_apply, Pi.pow_apply, exp_neg]
  field_simp
  ring
-- END READER entropy_deriv

/-- Positivity of the logarithmic overlap. -/
-- BEGIN READER entropy_nonneg
theorem entropy_nonneg (x : ℝ) : 0 ≤ entropy x := by
  exact mul_nonneg (exp_pos _).le (log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
-- END READER entropy_nonneg

/-- At the negative end bound the logarithm by the odds. -/
-- BEGIN READER entropy_left
theorem entropy_left : Tendsto entropy atBot (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall entropy_nonneg) ?_ tendsto_exp_atBot
  refine Eventually.of_forall fun x ↦ ?_
  unfold entropy
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  linarith [log_le_sub_one_of_pos (show 0 < 1 + exp x ^ 2 by positivity)]
-- END READER entropy_left

/-- At the positive end the logarithm is bounded by an affine function. -/
-- BEGIN READER entropy_right
theorem entropy_right : Tendsto entropy atTop (𝓝 0) := by
  have ha : Tendsto (fun x : ℝ ↦ x * exp (-x)) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hb : Tendsto (fun x : ℝ ↦ exp (-x)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hc : Tendsto (fun x : ℝ ↦ log 2 * exp (-x) + 2 * (x * exp (-x))) atTop (𝓝 0) := by
    simpa using (hb.const_mul (log 2)).add (ha.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall entropy_nonneg) ?_ hc
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have he := one_le_exp_iff.mpr hx
  have h := log_le_log (show 0 < 1 + exp x ^ 2 by positivity)
    (show 1 + exp x ^ 2 ≤ 2 * exp x ^ 2 by nlinarith)
  rw [log_mul (by norm_num) (by positivity), log_pow, log_exp] at h
  push_cast at h
  unfold entropy
  linarith [mul_le_mul_of_nonneg_left h (exp_pos (-x)).le]
-- END READER entropy_right

private theorem left_end :
    Tendsto (fun x ↦ 2 * arctan (exp x)) atBot (𝓝 0) := by
  simpa using (continuous_arctan.continuousAt.tendsto.comp tendsto_exp_atBot).const_mul 2

private theorem right_end :
    Tendsto (fun x ↦ 2 * arctan (exp x)) atTop (𝓝 π) := by
  simpa [Function.comp_def, show 2 * (π / 2) = π by ring] using
    ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      tendsto_exp_atTop).const_mul 2

/-- Exact leading constant of the Fisher overlap. -/
-- BEGIN READER fisher_integral
theorem fisher_integral : Integrable fisher ∧ (∫ u, fisher u) = π := by
  have hc : Continuous fisher := by unfold fisher; fun_prop (disch := intro x; positivity)
  have hp : ∀ x, 0 ≤ fisher x := by intro x; unfold fisher; positivity
  simpa using total_increase hc hp fisher_deriv left_end right_end
-- END READER fisher_integral

/-- Exact leading constant of the entropy overlap. -/
-- BEGIN READER entropy_integral
theorem entropy_integral : Integrable entropy ∧ (∫ u, entropy u) = π := by
  have hc : Continuous entropy := by unfold entropy; fun_prop (disch := intro x; positivity)
  simpa using total_increase hc entropy_nonneg entropy_deriv (left_end.sub entropy_left)
    (right_end.sub entropy_right)
-- END READER entropy_integral

/-- This form of dominated convergence works for every integrable profile. -/
-- BEGIN READER remove_damping
theorem remove_damping {f : ℝ → ℝ} (hi : Integrable f) :
    Tendsto (fun t : ℝ ↦ ∫ u, exp (-t * u ^ 2) * f u) (𝓝[≥] 0)
      (𝓝 (∫ u, f u)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖f u‖)
    (Eventually.of_forall fun t ↦ (show Continuous
      (fun u : ℝ ↦ exp (-t * u ^ 2)) by fun_prop).aestronglyMeasurable.mul
        hi.aestronglyMeasurable) ?_ hi.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 ≤ t := ht
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht') (sq_nonneg _)))
  · refine Eventually.of_forall fun x ↦ ?_
    have h : Continuous (fun t : ℝ ↦ exp (-t * x ^ 2) * f x) := by fun_prop
    simpa using h.continuousWithinAt (x := 0) (s := Set.Ici 0) |>.tendsto
-- END READER remove_damping

/-- The two leading constants agree even though the functions differ. -/
-- BEGIN READER damped_limits
theorem damped_limits :
    Tendsto (fun t : ℝ ↦ ∫ u, exp (-t * u ^ 2) * fisher u) (𝓝[≥] 0) (𝓝 π) ∧
    Tendsto (fun t : ℝ ↦ ∫ u, exp (-t * u ^ 2) * entropy u) (𝓝[≥] 0) (𝓝 π) := by
  exact ⟨fisher_integral.2 ▸ remove_damping fisher_integral.1,
    entropy_integral.2 ▸ remove_damping entropy_integral.1⟩
-- END READER damped_limits

/-- The exact cost of using one estimate for two competing values. -/
-- BEGIN READER competing_values
theorem competing_values (x y z a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * (x - z) ^ 2 + b * (y - z) ^ 2 =
      a * b / (a + b) * (x - y) ^ 2 + (a + b) * ((a * x + b * y) / (a + b) - z) ^ 2 := by
  field_simp
  ring
-- END READER competing_values

/-- Harmonic overlap in coordinates centered on the bisector. -/
-- BEGIN READER midpoint
theorem midpoint (u c : ℝ) (hc : 0 < c) :
    (c * exp (-u)) * (c * exp u) / (c * exp (-u) + c * exp u) = c / 2 * fisher u := by
  unfold fisher
  rw [exp_neg]
  field_simp
-- END READER midpoint

/-- A logarithmic displacement of the squared length gap compensates a factor of age. -/
-- BEGIN READER crossover
theorem crossover (h A s : ℝ) (hh : 0 < h) :
    A * h * exp ((16 * h * (log (1 / h) + s)) / (16 * h)) = A * exp s := by
  rw [mul_div_cancel_left₀ _ (by positivity : 16 * h ≠ 0), exp_add, exp_log (by positivity)]
  field_simp
-- END READER crossover

end RicciFlow.Bamler.CoverLoss
