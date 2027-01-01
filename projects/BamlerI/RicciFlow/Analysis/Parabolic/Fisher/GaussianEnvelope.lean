/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Scalar Gaussian propagation from entropy to information and gradient -/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis.Parabolic

/-- Widening a positive Gaussian denominator weakens its upper envelope. -/
theorem gaussian_exp_le_of_width_le {d τ c c' : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hcc : c ≤ c') :
    Real.exp (-d^2 / (c * τ)) ≤ Real.exp (-d^2 / (c' * τ)) := by
  apply Real.exp_le_exp.mpr
  simp only [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg d) (mul_pos hc hτ)
    (mul_le_mul_of_nonneg_right hcc hτ.le))

/-- A half-time information inequality and upper density/absolute entropy
envelopes give one information envelope uniformly away from backward time zero. -/
theorem information_envelope_of_half_time_bound
    {δ τ P B H c G u q E : ℝ} (hδ : 0 < δ) (hδτ : δ ≤ τ)
    (hH : 0 ≤ H) (hu : 0 ≤ u) (hE : 0 ≤ E)
    (hub : u ≤ P * G) (hqb : |q| ≤ B * G)
    (hinfo : τ / 2 * E ≤ H * (q + c * u)) :
    E ≤ (2 * H / δ) * (B + |c| * P) * G := by
  have hq : q + c * u ≤ (B + |c| * P) * G := by
    have hqu : q ≤ B * G := (le_abs_self q).trans hqb
    have hcu : c * u ≤ |c| * (P * G) :=
      (mul_le_mul_of_nonneg_right (le_abs_self c) hu).trans
        (mul_le_mul_of_nonneg_left hub (abs_nonneg c))
    nlinarith only [hqu, hcu]
  have hh : δ / 2 * E ≤ H * ((B + |c| * P) * G) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδτ (by norm_num)) hE).trans
      (hinfo.trans (mul_le_mul_of_nonneg_left hq hH))
  calc
    E = (2 / δ) * (δ / 2 * E) := by field_simp
    _ ≤ (2 / δ) * (H * ((B + |c| * P) * G)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Density and information envelopes with the same Gaussian yield the same
Gaussian envelope for the actual gradient norm, with no positive lower bound. -/
theorem sqrt_gradient_envelope_of_information
    {u Q B P G : ℝ} (hu : 0 < u) (hB : 0 ≤ B) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hinfo : Q / u ≤ B * G) (hub : u ≤ P * G) :
    Real.sqrt Q ≤ Real.sqrt (B * P) * G := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hG, ?_⟩
  have hh := mul_le_mul hinfo hub hu.le (mul_nonneg hB hG)
  have hcancel : Q / u * u = Q := div_mul_cancel₀ Q hu.ne'
  rw [hcancel] at hh
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hB hP)]
  nlinarith only [hh]

end RicciFlow.Analysis.Parabolic
