/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # Comparing two circular ramps and choosing a scale for finitely many samples

The comparison on squared radii applies to any positive solutions of the exact
circular-ramp ODE. The finite-sample lemma records the quantifiers used for an
arbitrary family once the geometric transfer estimates have been established.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace RicciFlow.Poincare.RampFamily

def speed (h x : ℝ) : ℝ := -(2 * x) / (x + h ^ 2)
def clock (h x : ℝ) : ℝ := x + h ^ 2 * Real.log x

-- BEGIN READER squared_radius_speed
theorem squared_radius_speed {R : ℝ → ℝ} {h t : ℝ}
    (hr : HasDerivAt R (-(R t) / ((R t) ^ 2 + h ^ 2)) t) :
    HasDerivAt (fun s => R s ^ 2) (speed h (R t ^ 2)) t := by
  convert hr.pow 2 using 1
  dsimp [speed]
  ring
-- END READER squared_radius_speed

-- BEGIN READER clock_derivative
theorem clock_derivative {h : ℝ} {x : ℝ → ℝ} {t : ℝ} (hx : 0 < x t)
    (hflow : HasDerivAt x (speed h (x t)) t) :
    HasDerivAt (fun s => clock h (x s)) (-2) t := by
  have hd : x t + h ^ 2 ≠ 0 := by positivity
  have hh := hflow.fun_add (((Real.hasDerivAt_log hx.ne').comp t hflow).const_mul (h ^ 2))
  convert hh using 1
  · rfl
  · dsimp [speed]
    field_simp [hx.ne', hd]
    ring
-- END READER clock_derivative

-- BEGIN READER common_clock
theorem common_clock {h : ℝ} {x : ℝ → ℝ} (hx : ∀ t, 0 < x t)
    (hflow : ∀ t, HasDerivAt x (speed h (x t)) t) (t : ℝ) :
    clock h (x t) = clock h (x 0) - 2 * t := by
  let F := fun s => clock h (x s) + 2 * s
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    simpa [F] using (clock_derivative (hx s) (hflow s)).fun_add ((hasDerivAt_id s).const_mul 2)
  have he := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) t 0
  dsimp [F] at he
  linarith
-- END READER common_clock

-- BEGIN READER difference_of_speeds
theorem difference_of_speeds {h x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    speed h y - speed h x = -(2 * h ^ 2 * (y - x)) /
      ((y + h ^ 2) * (x + h ^ 2)) := by
  have hd : x + h ^ 2 ≠ 0 := by positivity
  have he : y + h ^ 2 ≠ 0 := by positivity
  dsimp [speed]
  field_simp [hd, he]
  ring
-- END READER difference_of_speeds

-- BEGIN READER gap_derivative
theorem gap_derivative {h t : ℝ} {x y : ℝ → ℝ} (hx : 0 < x t) (hy : 0 < y t)
    (hX : HasDerivAt x (speed h (x t)) t) (hY : HasDerivAt y (speed h (y t)) t) :
    HasDerivAt (fun s => (y s - x s) ^ 2)
      (-(4 * h ^ 2 * (y t - x t) ^ 2) / ((y t + h ^ 2) * (x t + h ^ 2))) t := by
  have hf := (hY.fun_sub hX).pow 2
  convert hf using 1
  rw [difference_of_speeds hx hy]
  ring
-- END READER gap_derivative

-- BEGIN READER common_mesh
theorem common_mesh {h : ℝ} {x y : ℝ → ℝ} (hx : ∀ t, 0 < x t) (hy : ∀ t, 0 < y t)
    (hX : ∀ t, HasDerivAt x (speed h (x t)) t) (hY : ∀ t, HasDerivAt y (speed h (y t)) t)
    {a b : ℝ} (hab : a ≤ b) : |y b - x b| ≤ |y a - x a| := by
  let f := fun t => (y t - x t) ^ 2
  have hd (t : ℝ) := gap_derivative (hx t) (hy t) (hX t) (hY t)
  have hm : Antitone f := by
    apply antitone_of_deriv_nonpos
    · exact fun t => (hd t).differentiableAt
    · intro t
      change deriv (fun s => (y s - x s) ^ 2) t ≤ 0
      rw [(hd t).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
        (mul_nonneg (add_nonneg (hy t).le (sq_nonneg h)) (add_nonneg (hx t).le (sq_nonneg h)))
  exact sq_le_sq.mp (hm hab)
-- END READER common_mesh

-- BEGIN READER projected_area_gap
theorem projected_area_gap {h : ℝ} {x y : ℝ → ℝ} (hx : ∀ t, 0 < x t) (hy : ∀ t, 0 < y t)
    (hX : ∀ t, HasDerivAt x (speed h (x t)) t) (hY : ∀ t, HasDerivAt y (speed h (y t)) t)
    {a b : ℝ} (hab : a ≤ b) :
    |Real.pi * y b - Real.pi * x b| ≤ |Real.pi * y a - Real.pi * x a| := by
  simpa only [← mul_sub, abs_mul] using
    mul_le_mul_of_nonneg_left (common_mesh hx hy hX hY hab) (abs_nonneg Real.pi)
-- END READER projected_area_gap

-- BEGIN READER finite_sample_scale
theorem finite_sample_scale {Z : Type*} (samples : Finset Z)
    (good works : ℝ → Z → Prop) (neighbor : Z → Z → Prop)
    (cover : ∀ z, ∃ q ∈ samples, neighbor z q)
    (one : ∀ q ∈ samples, ∀ᶠ h in 𝓝[>] (0 : ℝ), good h q)
    (transfer : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z q, neighbor z q → good h q → works h z) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ z, works h z := by
  have allSamples : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ q ∈ samples, good h q :=
    (eventually_all_finset samples).mpr one
  filter_upwards [allSamples, transfer] with h hs ht z
  obtain ⟨q, hq, hn⟩ := cover z
  exact ht z q hn (hs q hq)
-- END READER finite_sample_scale

end RicciFlow.Poincare.RampFamily
