/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-! Uniform absorption of real powers into a Gaussian exponential gap. -/

noncomputable section
open Filter Set
open scoped Topology

namespace RicciFlow.Analysis

/-- A real power times a decaying exponential is uniformly bounded on x ≥ 1. -/
theorem exists_rpow_exp_bound (p : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → x ^ p * Real.exp (-a * x) ≤ C := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p a ha
  obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  have hc : ContinuousOn (fun x : ℝ => x ^ p * Real.exp (-a * x)) (Icc 1 (max 1 R)) := by
    apply ContinuousOn.mul _ (by fun_prop)
    intro x hx
    exact (Real.continuousAt_rpow_const _ _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx => ?_⟩
  by_cases hxR : x ≤ max 1 R
  · exact (hB (mem_image_of_mem _ ⟨hx, hxR⟩)).trans (le_max_right _ _)
  · exact (hR x ((le_max_right 1 R).trans (le_of_lt (lt_of_not_ge hxR)))).le.trans
      (le_max_left _ _)

/-- At scales 0 < s ≤ 1, any fixed inverse power can be absorbed into a strictly
weaker exponential. The constant is independent of s. -/
theorem exists_inverse_rpow_gaussian_absorption (p : ℝ) {a b : ℝ} (hab : b < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      (s⁻¹) ^ p * Real.exp (-a / s) ≤ C * Real.exp (-b / s) := by
  obtain ⟨C, hC, hbound⟩ := exists_rpow_exp_bound p (sub_pos.mpr hab)
  refine ⟨C, hC, fun s hs hs1 => ?_⟩
  have hinv : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
  have hb := mul_le_mul_of_nonneg_right (hbound s⁻¹ hinv) (Real.exp_pos (-b / s)).le
  have he : Real.exp (-(a - b) * s⁻¹) * Real.exp (-b / s) = Real.exp (-a / s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simpa only [mul_assoc, he] using hb

/-- Two adjacent inverse powers, the form arising from entropy density times
Gaussian heat density, share one uniform exponential bound. -/
theorem exists_inverse_rpow_affine_gaussian_absorption (p : ℝ) {a b P Q : ℝ}
    (hab : b < a) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 →
      (s⁻¹) ^ p * (P + Q / s) * Real.exp (-a / s) ≤ C * Real.exp (-b / s) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_inverse_rpow_gaussian_absorption p hab
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_inverse_rpow_gaussian_absorption (p + 1) hab
  refine ⟨1 + P * C₀ + Q * C₁, by positivity, fun s hs hs1 => ?_⟩
  have he : (s⁻¹) ^ p * (P + Q / s) * Real.exp (-a / s) =
      P * ((s⁻¹) ^ p * Real.exp (-a / s)) +
        Q * ((s⁻¹) ^ (p + 1) * Real.exp (-a / s)) := by
    rw [Real.rpow_add (by positivity : 0 < s⁻¹), Real.rpow_one]
    ring
  rw [he]
  have hh := add_le_add (mul_le_mul_of_nonneg_left (hb₀ s hs hs1) hP)
    (mul_le_mul_of_nonneg_left (hb₁ s hs hs1) hQ)
  have hp := Real.exp_pos (-b / s)
  nlinarith

/-- The inverse-volume scaling and heat prefactor combine into the single
curvature-time variable δ²t. -/
theorem curvature_heat_prefactor (n : ℕ) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    (δ⁻¹) ^ n * t ^ (-(n : ℝ) / 2) = ((δ ^ 2 * t)⁻¹) ^ ((n : ℝ) / 2) := by
  rw [Real.inv_rpow (by positivity), Real.mul_rpow (sq_nonneg δ) ht.le, mul_inv_rev]
  have he : (δ ^ 2) ^ ((n : ℝ) / 2) = δ ^ n := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le]
    convert Real.rpow_natCast δ n using 1
    congr 1
    ring
  rw [he, ← Real.rpow_neg ht.le, ← inv_pow]
  have hn : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
  rw [hn, mul_comm]

end RicciFlow.Analysis
