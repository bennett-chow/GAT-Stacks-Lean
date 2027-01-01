/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Averaging the logarithmic gradient estimate

The function exp(1 - x²) is convex on [1, ∞). Integrate its lower
bound before inverting. The heat equation and the gradient estimate
are separate inputs to the application to Bamler I, Section 10.
-/

namespace RicciFlow.Bamler

open MeasureTheory Set Filter

/-- The convex branch of the Gaussian profile used for the logarithmic estimate. -/
-- BEGIN READER convexOn_gaussian_profile
theorem convexOn_gaussian_profile :
    ConvexOn ℝ (Ici 1) (fun x : ℝ => Real.exp (1 - x ^ 2)) := by
  have first (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (1 - y ^ 2))
      (Real.exp (1 - x ^ 2) * (-(2 * x))) x := by
    convert ((hasDerivAt_pow 2 x).const_sub 1).exp using 1
    ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 1)
    (f' := fun x => Real.exp (1 - x ^ 2) * (-(2 * x)))
    (f'' := fun x => Real.exp (1 - x ^ 2) * (4 * x ^ 2 - 2))
    ((Real.continuous_exp.comp (continuous_const.sub
      ((continuous_id' : Continuous (fun x : ℝ => x)).pow 2))).continuousOn)
    (fun x _ => (first x).hasDerivWithinAt) ?_ ?_
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert (first x).mul (((hasDerivAt_id' x).const_mul 2).neg) using 1
    simp only [Pi.neg_apply]
    ring
  · intro x hx
    have h : 1 ≤ x := interior_subset hx
    exact mul_nonneg (Real.exp_pos _).le (by nlinarith)
-- END READER convexOn_gaussian_profile

/-- Given an integrable profile bounded above by its value at the pole plus a cost,
a small Gaussian average forces a lower bound at the pole after paying the mean cost. -/
-- BEGIN READER sqrt_log_le_add_mean_cost
theorem sqrt_log_le_add_mean_cost {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F D : X → ℝ} {a δ : ℝ}
    (hF : Integrable F μ) (hD : Integrable D μ)
    (hfloor : ∀ᵐ x ∂μ, 1 ≤ F x) (hcost : ∀ᵐ x ∂μ, F x ≤ a + D x)
    (havg : (∫ x, Real.exp (1 - F x ^ 2) ∂μ) ≤ δ) :
    Real.sqrt (1 - Real.log δ) ≤ a + ∫ x, D x ∂μ := by
  let g : ℝ → ℝ := fun z => Real.exp (1 - z ^ 2)
  have hg : Continuous g :=
    Real.continuous_exp.comp (continuous_const.sub
      ((continuous_id' : Continuous (fun x : ℝ => x)).pow 2))
  have hgi : Integrable (g ∘ F) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hg.comp_aestronglyMeasurable hF.1) ?_
    filter_upwards [hfloor] with x hx
    change ‖Real.exp (1 - F x ^ 2)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith
  have hm : 1 ≤ ∫ x, F x ∂μ := by
    simpa using integral_mono_ae (integrable_const (1 : ℝ)) hF hfloor
  have hu : (∫ x, F x ∂μ) ≤ a + ∫ x, D x ∂μ := by
    have hh := integral_mono_ae hF ((integrable_const a).add hD) hcost
    simp only [Pi.add_apply] at hh
    rwa [integral_add (integrable_const a) hD, integral_const, probReal_univ,
      one_smul] at hh
  have hh : Real.exp (1 - (∫ x, F x ∂μ) ^ 2) ≤ δ :=
    (convexOn_gaussian_profile.map_integral_le hg.continuousOn isClosed_Ici
      hfloor hF hgi).trans havg
  have hp : 0 < δ := (Real.exp_pos _).trans_le hh
  have he := (Real.le_log_iff_exp_le hp).mpr hh
  exact (Real.sqrt_le_left (le_trans zero_le_one hm)).mpr (by linarith) |>.trans hu
-- END READER sqrt_log_le_add_mean_cost

end RicciFlow.Bamler
