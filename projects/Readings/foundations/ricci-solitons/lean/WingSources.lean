/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Which sources can contribute to the sharp decay estimate?

In flat coordinates q and b are the sine and cosine of the half angle.
The source direction has horizontal component m and unsigned vertical
component n. The geometric derivative bounds and passage from the
smooth soliton to this planar estimate are separate.
-/

namespace RicciFlow.Geometry.WingSources

-- BEGIN READER cap_slope
theorem cap_slope {q b m n : ℝ} (hq : 0 < q) (hb : 0 < b)
    (hc : q ^ 2 + b ^ 2 = 1) (hd : m ^ 2 + n ^ 2 = 1)
    (hn : 0 ≤ n) (hm : m ≤ q) : 0 ≤ q * n / b - m := by
  rw [sub_nonneg, le_div_iff₀ hb]
  by_cases h : m ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h hb.le).trans (by positivity)
  have hl : 0 ≤ m := le_of_not_ge h
  have he : (q * n) ^ 2 - (m * b) ^ 2 = q ^ 2 - m ^ 2 := by
    linear_combination q ^ 2 * hd - m ^ 2 * hc
  have hsq : m ^ 2 ≤ q ^ 2 := by gcongr
  nlinarith [mul_nonneg hq.le hn]
-- END READER cap_slope

-- BEGIN READER disk_support
theorem disk_support {q b m n x y ε : ℝ} (hq : 0 < q) (hb : 0 < b)
    (hc : q ^ 2 + b ^ 2 = 1) (hd : m ^ 2 + n ^ 2 = 1)
    (hn : 0 ≤ n) (hm : m ≤ q) (hxy : x ^ 2 + y ^ 2 ≤ 1) (hx : q - ε ≤ x) :
    m * x + n * y ≤ q * m + b * n + (q * n / b - m) * ε := by
  have hu : q * x + b * y ≤ 1 := by nlinarith [sq_nonneg (x - q), sq_nonneg (y - b)]
  have ht : n * y ≤ n / b * (1 - q * x) := by
    have h1 : y ≤ (1 - q * x) / b := (le_div_iff₀ hb).mpr (by linarith)
    calc
      _ ≤ n * ((1 - q * x) / b) := mul_le_mul_of_nonneg_left h1 hn
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left hx (cap_slope hq hb hc hd hn hm)
  have h0 : n / b * (1 - q ^ 2) = b * n := by
    rw [show 1 - q ^ 2 = b ^ 2 by linarith]
    field_simp
  rw [mul_div_assoc] at hs ⊢
  linarith only [ht, hs, h0]
-- END READER disk_support

-- BEGIN READER angular_identity
theorem angular_identity {q b m n : ℝ} (hc : q ^ 2 + b ^ 2 = 1) (hd : m ^ 2 + n ^ 2 = 1) :
    (m - (2 * q ^ 2 - 1)) ^ 2 + (n - 2 * q * b) ^ 2 =
      2 * (1 + m - 2 * q * (q * m + b * n)) := by
  linear_combination 4 * q ^ 2 * hc + hd
-- END READER angular_identity

-- BEGIN READER transverse
theorem transverse {q b m n : ℝ} (hc : q ^ 2 + b ^ 2 = 1) (hd : m ^ 2 + n ^ 2 = 1) :
    (n - 2 * b * (q * m + b * n)) ^ 2 ≤ 2 * (1 + m - 2 * q * (q * m + b * n)) := by
  have h : (n - 2 * b * (q * m + b * n)) ^ 2 + (1 + m - 2 * q * (q * m + b * n)) ^ 2 =
      2 * (1 + m - 2 * q * (q * m + b * n)) := by
    linear_combination 4 * (q * m + b * n) ^ 2 * hc + hd
  linarith only [h, sq_nonneg (1 + m - 2 * q * (q * m + b * n))]
-- END READER transverse

-- BEGIN READER windows
theorem windows {q b m n r s C : ℝ} (hq : 0 < q) (hc : q ^ 2 + b ^ 2 = 1)
    (hd : m ^ 2 + n ^ 2 = 1) (hr : 0 ≤ r) (hs : s - C ≤ r * (q * m + b * n)) :
    let E := r * (1 + m) - 2 * q * s + 2 * q * C
    0 ≤ E ∧ (r * n - 2 * b * s) ^ 2 ≤ 4 * r * E + 4 * (E / q) ^ 2 + 16 * C ^ 2 := by
  intro E
  let M := q * m + b * n
  let J := 1 + m - 2 * q * M
  let D := r * M - s + C
  have he : E = r * J + 2 * q * D := by unfold E D J; ring
  have ht : (n - 2 * b * M) ^ 2 ≤ 2 * J := transverse hc hd
  have hj : 0 ≤ r * J := mul_nonneg hr (by linarith [sq_nonneg (n - 2 * b * M)])
  have hD : 0 ≤ D := by unfold D M; linarith
  have hle : 2 * D ≤ E / q := (le_div_iff₀ hq).mpr (by linarith)
  have hf : (r * (n - 2 * b * M)) ^ 2 ≤ 2 * r * E := by
    calc
      _ = r ^ 2 * (n - 2 * b * M) ^ 2 := by ring
      _ ≤ r ^ 2 * (2 * J) := by gcongr
      _ ≤ _ := by rw [he]; nlinarith only [show 0 ≤ r * q * D by positivity]
  have hg : (2 * b * (D - C)) ^ 2 ≤ 2 * (E / q) ^ 2 + 8 * C ^ 2 := by
    calc
      _ = 4 * b ^ 2 * (D - C) ^ 2 := by ring
      _ ≤ 4 * 1 * (D - C) ^ 2 := by
        have hb : b ^ 2 ≤ 1 := by nlinarith
        gcongr
      _ ≤ _ := by
        have h2 : (2 * D) ^ 2 ≤ (E / q) ^ 2 := by gcongr
        nlinarith only [h2, sq_nonneg (D + C)]
  refine ⟨by rw [he]; positivity, ?_⟩
  rw [show r * n - 2 * b * s = r * (n - 2 * b * M) + 2 * b * (D - C) by unfold D; ring]
  nlinarith only [hf, hg, sq_nonneg (r * (n - 2 * b * M) - 2 * b * (D - C))]
-- END READER windows

-- BEGIN READER spread
theorem spread {r s A E q C η : ℝ} (ha : 0 < A) (hq : 0 < q) (hs : 1 ≤ s)
    (he : 0 ≤ E) (hr : r ≤ A * s) (hE : E ≤ A * s)
    (hη : η ^ 2 ≤ 4 * r * E + 4 * (E / q) ^ 2 + 16 * C ^ 2) :
    let K := 4 * A * (1 + 1 / q ^ 2)
    η ^ 2 / (2 * K * s) ≤ E / 2 + 8 * C ^ 2 / K := by
  intro K
  have hk : 0 < K := by unfold K; positivity
  have hr' := mul_le_mul_of_nonneg_right hr he
  have he' : (E / q) ^ 2 ≤ A * s * E / q ^ 2 := by
    rw [div_pow]
    gcongr
    simpa [sq] using mul_le_mul_of_nonneg_right hE he
  have hu : η ^ 2 ≤ K * s * E + 16 * C ^ 2 := by
    unfold K
    calc
      _ ≤ 4 * (A * s * E) + 4 * (A * s * E / q ^ 2) + 16 * C ^ 2 := by
        linarith only [hη, hr', he']
      _ = _ := by ring
  have hs' : 0 < s := by linarith
  apply (div_le_iff₀ (by positivity : 0 < 2 * K * s)).mpr
  calc
    _ ≤ K * s * E + 16 * C ^ 2 * s := by
      nlinarith only [hu, mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hs)]
    _ = _ := by field_simp; ring
-- END READER spread

end RicciFlow.Geometry.WingSources
