/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # A positive comparison function for a three-dimensional expanding soliton

Use the outward potential F, so |∇F|² = F - R and D F = F + 3/2 for
D = Δ + ∇F · ∇. In the exponential integral for P set t = 1 - u².
This removes the singular density at t = 1. The first three moments
are P, P' and P''. No curvature decay or compactness enters this
one-variable calculation.
-/

open Real Set Filter Topology MeasureTheory

namespace RicciFlow.Geometry.ExpanderBarrier

noncomputable def density (n : ℕ) (F u : ℝ) : ℝ :=
  2 * (u ^ 2 - 1) ^ n * exp ((u ^ 2 - 1) * F)

noncomputable def moment (n : ℕ) (F : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, density n F u

private theorem cont (n : ℕ) (F : ℝ) : Continuous (density n F) := by
  unfold density
  fun_prop

private theorem density_deriv (n : ℕ) (F u : ℝ) :
    HasDerivAt (fun x => density n x u) (density (n + 1) F u) F := by
  have hv := (((hasDerivAt_id' F).const_mul (u ^ 2 - 1)).exp).const_mul (2 * (u ^ 2 - 1) ^ n)
  unfold density
  convert hv using 1
  ring

-- BEGIN READER moment_deriv
theorem moment_deriv (n : ℕ) (F : ℝ) :
    HasDerivAt (moment n) (moment (n + 1) F) F := by
  let K := Icc (F - 1) (F + 1)
  have hk : K ∈ 𝓝 F := Icc_mem_nhds (by linarith) (by linarith)
  have cc : Continuous (fun p : ℝ × ℝ => density (n + 1) p.1 p.2) := by
    unfold density
    fun_prop
  obtain ⟨M, hM⟩ := (show IsCompact (K ×ˢ Icc (0 : ℝ) 1) from
    isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cc.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := density n) (F' := density (n + 1)) (bound := fun _ => M) hk
    (Eventually.of_forall fun x => (cont n x).aestronglyMeasurable)
    ((cont n F).intervalIntegrable _ _) (cont (n + 1) F).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_).2
  · refine Eventually.of_forall fun u hu x hx => hM (x, u) ⟨hx, ?_⟩
    rw [uIoc_of_le zero_le_one] at hu
    exact ⟨hu.1.le, hu.2⟩
  · exact Eventually.of_forall fun u _ x _ => density_deriv n x u
-- END READER moment_deriv

-- BEGIN READER positive
theorem positive (F : ℝ) : 0 < moment 0 F := by
  refine intervalIntegral.integral_pos zero_lt_one (cont 0 F).continuousOn ?_ ?_
  · intro u _
    simp [density, (exp_pos _).le]
  · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
    simp [density, exp_pos]
-- END READER positive

-- BEGIN READER second_nonneg
theorem second_nonneg (F : ℝ) : 0 ≤ moment 2 F := by
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u _
  unfold density
  positivity
-- END READER second_nonneg

private theorem primitive (F u : ℝ) :
    HasDerivAt (fun x => x * (x ^ 2 - 1) * exp ((x ^ 2 - 1) * F))
      (F * density 2 F u + (F + 3 / 2) * density 1 F u + density 0 F u) u := by
  have hv := hasDerivAt_id' u
  have hp := (hv.pow 2).sub_const 1
  have h := (hv.mul hp).mul (hp.mul_const F).exp
  unfold density
  convert h using 1
  simp only [Pi.pow_apply, Pi.mul_apply]
  ring

-- BEGIN READER ode
theorem ode (F : ℝ) :
    F * moment 2 F + (F + 3 / 2) * moment 1 F + moment 0 F = 0 := by
  have h (n : ℕ) := (cont n F).intervalIntegrable (μ := volume) 0 1
  have h₂ := (h 2).const_mul F
  have h₁ := (h 1).const_mul (F + 3 / 2)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => primitive F u) ((h₂.add h₁).add (h 0))
  rw [intervalIntegral.integral_add (h₂.add h₁) (h 0),
    intervalIntegral.integral_add h₂ h₁, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hh
  simpa [moment] using hh
-- END READER ode

-- BEGIN READER moment_gap
theorem moment_gap (F : ℝ) : 0 < -moment 1 F - moment 2 F := by
  have h (n : ℕ) := (cont n F).intervalIntegrable (μ := volume) 0 1
  have ht : 0 < ∫ u in (0 : ℝ)..1, -density 1 F u - density 2 F u := by
    have hc : Continuous (fun u => -density 1 F u - density 2 F u) :=
      (cont 1 F).neg.sub (cont 2 F)
    have iden (u : ℝ) : -density 1 F u - density 2 F u =
        2 * u ^ 2 * (1 - u ^ 2) * exp ((u ^ 2 - 1) * F) := by unfold density; ring
    refine intervalIntegral.integral_pos zero_lt_one hc.continuousOn ?_ ?_
    · intro u hu
      rw [iden]
      have : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      positivity
    · refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
      rw [iden]
      have : 0 < 1 - ((1 : ℝ) / 2) ^ 2 := by norm_num
      positivity
  rw [intervalIntegral.integral_sub (f := fun u => -density 1 F u) (h 1).neg (h 2),
    intervalIntegral.integral_neg] at ht
  exact ht
-- END READER moment_gap

-- BEGIN READER strict_comparison
theorem strict_comparison {F : ℝ} (hF : -3 / 2 < F) :
    3 * moment 2 F < 2 * moment 0 F := by
  have hp := mul_pos (show 0 < F + 3 / 2 by linarith) (moment_gap F)
  linarith [ode F]
-- END READER strict_comparison

-- BEGIN READER radial_equation
theorem radial_equation (F R : ℝ) :
    (F - R) * moment 2 F + (F + 3 / 2) * moment 1 F + moment 0 F = -R * moment 2 F := by
  linear_combination ode F
-- END READER radial_equation

-- BEGIN READER negative_test
theorem negative_test {F R s : ℝ} (hF : -3 / 2 < F) (hR : R < 0)
    (hs : R ^ 2 ≤ 3 * s) :
    -2 * s * moment 0 F + R ^ 2 * moment 2 F < 0 := by
  have hm := mul_lt_mul_of_pos_left (strict_comparison hF) (sq_pos_of_neg hR)
  have hp := mul_le_mul_of_nonneg_right hs (positive F).le
  linarith
-- END READER negative_test

-- BEGIN READER lower_bound
theorem lower_bound {F : ℝ} (hF : 0 ≤ F) : 2 * exp (-2) / (1 + F) ≤ moment 0 F := by
  let a := 1 - 1 / (1 + F)
  have h : 0 < 1 + F := by positivity
  have h₁ : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith))
  have h₂ : a ≤ 1 := sub_le_self _ (by positivity)
  have he (x : ℝ) (hx : x ∈ Icc a 1) : 2 * exp (-2) ≤ density 0 F x := by
    have ha : (1 - x) * (1 + F) ≤ 1 := by
      rw [← le_div_iff₀ h]
      have := hx.1
      unfold a at this
      linarith
    have hh : (1 - x) * F ≤ 1 := by nlinarith [hx.2]
    have hn : -2 ≤ (x ^ 2 - 1) * F := by nlinarith [mul_nonneg (sq_nonneg (x - 1)) hF]
    simp only [density, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hn) (by norm_num)
  calc
    _ = ∫ _ in a..1, 2 * exp (-2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold a
      ring
    _ ≤ ∫ u in a..1, density 0 F u :=
      intervalIntegral.integral_mono_on h₂ intervalIntegrable_const
        ((cont 0 F).intervalIntegrable _ _) he
    _ ≤ _ := intervalIntegral.integral_mono_interval h₁ h₂ le_rfl
      (Eventually.of_forall fun x => by simp [density, (exp_pos _).le])
      ((cont 0 F).intervalIntegrable _ _)
-- END READER lower_bound

end RicciFlow.Geometry.ExpanderBarrier
