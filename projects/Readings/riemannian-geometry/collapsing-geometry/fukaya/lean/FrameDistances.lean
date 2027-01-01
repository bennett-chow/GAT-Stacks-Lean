/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The frame bundle example and the four-point comparison

The geometric formulas supplying the inputs are proved in the written exposition.
In the distance estimates all six inputs are squared distances after scaling.
-/

namespace RicciFlow.FrameDistances

/-- Differentiate the curvature function of the warped base at the chosen coordinate. -/
theorem curvature_derivative (k : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (k * x) /
      (4 * (1 + Real.sin (k * x) / (4 * k ^ 2)))) (k / 4) 0 := by
  have s : HasDerivAt (fun x : ℝ => Real.sin (k * x)) k 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul k).sin
  have f := ((s.div_const (4 * k ^ 2)).const_add 1).const_mul 4
  have h := s.div f (by simp)
  simp only [mul_zero, Real.sin_zero, zero_div, add_zero, mul_one, zero_mul, sub_zero] at h
  convert h using 1
  ring

/-- Contract the coordinate curvature pairing with the tilted vector, before normalization. -/
theorem block_contraction (p L k s : ℝ) (hL : 0 < L) :
    -(2 * p ^ 2 - L ^ 2 * p * k / 2 + 2 * (-p + s / L) * (-L ^ 2 * k / 4)) / 2
        + (2 * p) ^ 2 / 4 = 2 * s * (L * k / 8) := by
  field_simp
  ring

/-- The Euclidean comparison for three tangent vectors keeps the centroid remainder. -/
theorem tangent_triangle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    ‖a - b‖ ^ 2 + ‖a - c‖ ^ 2 + ‖b - c‖ ^ 2 =
      3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) - ‖a + b + c‖ ^ 2 := by
  simp only [norm_sub_sq_real, norm_add_sq_real, inner_add_left]
  ring

/-- Pay the linear energy error out of the squared deviation from a segment. -/
theorem energy_remainder (energy flat first h d : ℝ)
    (hbound : flat + d ^ 2 + h * first - 80 * h * d - 2304 * h ^ 2 ≤ energy) :
    flat + h * first - 4000 * h ^ 2 ≤ energy := by
  linarith [sq_nonneg (d - 40 * h), sq_nonneg h]

/-- Six one-sided estimates give a strictly positive excess at small positive scale. -/
theorem six_distances (p h ab ac bc oa ob oc : ℝ) (hh : 0 < h) (hsmall : 48000 * h ≤ 1)
    (hab : 9 * p ^ 2 + 2 - 4000 * h ^ 2 ≤ ab)
    (hac : 9 * p ^ 2 + 2 - 4000 * h ^ 2 ≤ ac)
    (hbc : 8 + 2 * h - 4000 * h ^ 2 ≤ bc)
    (hoa : oa ≤ 4 * p ^ 2 + 4000 * h ^ 2)
    (hob : ob ≤ p ^ 2 + 2 + 4000 * h ^ 2)
    (hoc : oc ≤ p ^ 2 + 2 + 4000 * h ^ 2) :
    h ≤ ab + ac + bc - 3 * (oa + ob + oc) := by
  linarith [mul_le_mul_of_nonneg_right hsmall hh.le]

/-- Transfer the positive excess through distortion and use the comparison after scaling. -/
theorem distortion_cost (h ε C S T S' T' : ℝ) (hh : 0 < h) (he : 0 ≤ ε)
    (hbudget : 60000 * ε ≤ h) (hsize : S + 3 * T ≤ 6912) (hexcess : h ≤ S - 3 * T)
    (hs : (1 - 4 * ε) * S ≤ S') (ht : T' ≤ (1 + 4 * ε) * T)
    (hcomp : S' - 3 * T' ≤ 4 * (C * h ^ 2) * 48 ^ 4) :
    1 / (8 * 48 ^ 4 * h) ≤ C := by
  have hlow : h / 2 ≤ S' - 3 * T' := by
    linarith [mul_le_mul_of_nonneg_left hsize he]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * 48 ^ 4 * h)).2
  apply le_of_mul_le_mul_right _ hh
  linarith

/-- Select a frequency in the required range for every sufficiently small log distortion. -/
theorem select_frequency (ε : ℝ) (he : 0 < ε) (hsmall : 60000 * 96000 * ε ≤ 1) :
    ∃ k : ℕ, 48000 ≤ (k : ℝ) ∧ 60000 * ε ≤ 1 / (k : ℝ) ∧
      1 / (120000 * ε) ≤ (k : ℝ) := by
  let r := 1 / (60000 * ε)
  have hr : 96000 ≤ r := by
    apply (le_div_iff₀ (by positivity : 0 < 60000 * ε)).2
    linarith
  let k := ⌊r⌋₊
  have hl : (k : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hu : r < (k : ℝ) + 1 := Nat.lt_floor_add_one r
  have hk : 48000 ≤ (k : ℝ) := by linarith
  refine ⟨k, hk, ?_, ?_⟩
  · apply (le_div_iff₀ (by linarith : (0 : ℝ) < k)).2
    have := (le_div_iff₀ (by positivity : 0 < 60000 * ε)).1 hl
    linarith
  · have hhalf : 1 / (120000 * ε) = r / 2 := by
      dsimp [r]
      field_simp
      ring
    linarith

end RicciFlow.FrameDistances
