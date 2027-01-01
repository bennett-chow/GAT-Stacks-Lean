/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Sectional curvature under projection

These checks isolate implications used in the written proof. The comparison of
local metrics, the submersion identity and the extraction of motions are geometric inputs.
-/

namespace RicciFlow.SectionalBounds

/-- Test the vertical pairing on the vector itself and use the horizontal curvature identity. -/
theorem projection_interval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E) (b a K Q β : ℝ) (hl : b ≤ K) (hu : K ≤ a)
    (hA : ∀ Z : E, inner ℝ A Z ≤ β * ‖Z‖) (hq : Q = K + 3 * ‖A‖ ^ 2) :
    b ≤ Q ∧ Q ≤ a + 3 * β ^ 2 := by
  have h := hA A
  rw [real_inner_self_eq_norm_sq] at h
  constructor
  · linarith [sq_nonneg ‖A‖]
  · nlinarith [sq_nonneg (β - ‖A‖)]

/-- Compare both disk losses after division by pi and the fourth power of the radius. -/
theorem disk_constants (Q K B : ℝ)
    (h : (Q - K) / 12 ≤ B / 4) (hb : 0 ≤ B) :
    Q ≤ K + 3 * B ∧ (Q - K) / 12 ≤ B / 2 ∧ Q ≤ K + 6 * B := by
  constructor
  · linarith
  constructor <;> linarith

/-- Differentiate the transverse radius of a screw quotient. -/
theorem screw_speed {f : ℝ → ℝ} {r v : ℝ} (c : ℝ) (hf : HasDerivAt f v r) :
    HasDerivAt (fun x => f x / Real.sqrt (1 + c ^ 2 * (f x) ^ 2))
      (v / (Real.sqrt (1 + c ^ 2 * (f r) ^ 2)) ^ 3) r := by
  have hp : 0 < 1 + c ^ 2 * (f r) ^ 2 := by positivity
  have hs := (((hf.pow 2).const_mul (c ^ 2)).const_add 1).sqrt hp.ne'
  have h := hf.div hs (Real.sqrt_pos.mpr hp).ne'
  convert h using 1
  have he := Real.sq_sqrt hp.le
  have hn := (Real.sqrt_pos.mpr hp).ne'
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  field_simp
  rw [he]
  ring

/-- Differentiate the speed with the Jacobi acceleration as input, including a zero radius. -/
theorem screw_acceleration {f g : ℝ → ℝ} {r : ℝ} (c k : ℝ)
    (hf : HasDerivAt f (g r) r) (hg : HasDerivAt g (-k * f r) r) :
    HasDerivAt (fun x => g x / (Real.sqrt (1 + c ^ 2 * (f x) ^ 2)) ^ 3)
      (-(k / (1 + c ^ 2 * (f r) ^ 2) +
        3 * c ^ 2 * (g r) ^ 2 / (1 + c ^ 2 * (f r) ^ 2) ^ 2) *
        (f r / Real.sqrt (1 + c ^ 2 * (f r) ^ 2))) r := by
  have hp : 0 < 1 + c ^ 2 * (f r) ^ 2 := by positivity
  have hs := (((hf.pow 2).const_mul (c ^ 2)).const_add 1).sqrt hp.ne'
  have hn := (Real.sqrt_pos.mpr hp).ne'
  have h := hg.div (hs.pow 3) (pow_ne_zero _ hn)
  convert h using 1
  have he := Real.sq_sqrt hp.le
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  generalize Real.sqrt (1 + c ^ 2 * f r ^ 2) = u at *
  rw [← he]
  field_simp
  ring

/-- If a unit orbit has a unit antipode, two of its representatives must coincide. -/
theorem orbit_antipode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huw : 2 ≤ ‖u - w‖) (hvw : 2 ≤ ‖v - w‖) : u = v := by
  have unique : ∀ x : E, ‖x‖ = 1 → 2 ≤ ‖x - w‖ → x = -w := by
    intro x hx h
    have he : ‖x + w‖ ^ 2 + ‖x - w‖ ^ 2 = 4 := by
      rw [norm_add_sq_real, norm_sub_sq_real, hx, hw]
      ring
    have hz : ‖x + w‖ = 0 := by nlinarith [norm_nonneg (x + w)]
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hz)
  exact (unique u hu huw).trans (unique v hv hvw).symm

/-- A uniform estimate for the Jacobi integral equation and the inverse of the normalized matrix. -/
theorem jacobi_bounds (m e d : ℝ) (hd : 0 ≤ d) (hs : d ≤ 1)
    (hm : m ≤ 1 + d * m / 6) (he : e ≤ d * m / 6) :
    m ≤ 6 / (6 - d) ∧ e ≤ d / (6 - d) ∧ (1 - e) * 5 ≥ 4 := by
  constructor
  · apply (le_div_iff₀ (by linarith : 0 < 6 - d)).2
    linarith
  have hb : e * (6 - d) ≤ d := by
    linarith [mul_le_mul_of_nonneg_left hm hd,
      mul_le_mul_of_nonneg_left he (show 0 ≤ 6 - d by linarith)]
  refine ⟨(le_div_iff₀ (by linarith : 0 < 6 - d)).2 hb, ?_⟩
  by_contra! h
  nlinarith

/-- The derivative of a normalized generator cannot vanish after the change of connection. -/
theorem jet_survival (B C v e : ℝ) (hc : 0 < C)
    (hchange : 1 ≤ C * B + e * v) (hsmall : e * v ≤ 1 / 2) :
    1 / (2 * C) ≤ B := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * C)).2
  linarith

/-- Approximate a continuous flow parameter by the time of an integer power. -/
theorem power_time (s : ℝ) (n : ℕ) (hs : 0 ≤ s) (hn : 0 < (n : ℝ)) :
    0 ≤ s - (⌊s * n⌋₊ : ℝ) / n ∧ s - (⌊s * n⌋₊ : ℝ) / n < 1 / n := by
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hn).2 (Nat.floor_le (mul_nonneg hs hn.le)))
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hn, add_comm]
    exact Nat.lt_floor_add_one _

end RicciFlow.SectionalBounds
