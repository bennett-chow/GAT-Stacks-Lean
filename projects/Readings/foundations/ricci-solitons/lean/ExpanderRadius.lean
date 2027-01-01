/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Euclidean volume growth from the radial flux bound

Let V be ball volume and A the radial area. The geometric inputs to the
calculus argument are the flux inequality, the radial area bound one unit
earlier, local absolute continuity and almost everywhere differentiation.
Absorb the loss by translating the radius in V(r) / r^n. This argument
does not require differentiability at every radius.
-/

open MeasureTheory Set Filter Topology

namespace RicciFlow.Geometry.ExpanderRadius

/-- A and B are the areas at r and r-1. The scalar integrals over the
corresponding balls are I and J. K is the error from the last unit. -/
structure Flux (n : ℕ) (r C K V A B I J : ℝ) : Prop where
  volume : 0 ≤ V
  area : 0 ≤ A
  inside : 0 ≤ J
  comparison : (r - 1) * B ≤ n * V
  boundary : (n : ℝ) / 2 * V + I ≤ (r / 2 + C) * A + I - J + K / r * B

variable {n : ℕ} {r C K V A B I J d : ℝ}

-- BEGIN READER cancel_scalar
theorem cancel_scalar (hr : 2 ≤ r) (hk : 0 ≤ K) (h : Flux n r C K V A B I J) :
    n * V ≤ (r + 2 * C) * A + 4 * K / r ^ 2 * (n * V) := by
  have hp : 0 < r := by linarith
  have hv := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.volume
  have hb : r * B ≤ 2 * (n * V) := by
    rcases le_total B 0 with hh | hh
    · linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hh]
    · nlinarith [h.comparison, mul_nonneg (sub_nonneg.mpr hr) hh]
  have he : 2 * (K / r * B) ≤ 4 * K / r ^ 2 * (n * V) := by
    have := mul_le_mul_of_nonneg_left hb hk
    field_simp
    linarith
  linarith [h.boundary, h.inside]
-- END READER cancel_scalar

-- BEGIN READER shift
theorem shift (hr : 2 ≤ r) (hd : 0 ≤ d) (ht : 2 * d ≤ r)
    (ha : 0 ≤ A) (h : V ≤ (r + d) * A + d / r ^ 2 * V) :
    V ≤ (r + 2 * d) * A := by
  have hp : 0 < r := by linarith
  have he : r + 2 * d ≤ r ^ 2 := by nlinarith
  have ht' : d / r ^ 2 * (r + 2 * d) ≤ d := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left he hd
  have hc : 0 < 1 - d / r ^ 2 := sub_pos.mpr
    ((div_lt_one (by positivity)).mpr (by linarith))
  apply le_of_mul_le_mul_left _ hc
  linarith [mul_le_mul_of_nonneg_right ht' ha]
-- END READER shift

-- BEGIN READER translated_flux
theorem translated_flux (hr : 2 ≤ r) (hc : 2 * C ≤ d) (hk : 0 ≤ K) (hd : 4 * K ≤ d)
    (ht : 2 * d ≤ r) (h : Flux n r C K V A B I J) : n * V ≤ (r + 2 * d) * A := by
  apply shift hr (by linarith) ht h.area
  apply (cancel_scalar hr hk h).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) h.area)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (sq_nonneg r))
      (mul_nonneg (Nat.cast_nonneg _) h.volume))
-- END READER translated_flux

noncomputable def weight (n : ℕ) (d t : ℝ) := ((t + 2 * d) ^ n)⁻¹

-- BEGIN READER derivative
theorem derivative (n : ℕ) (hp : 0 < r + 2 * d) :
    HasDerivAt (weight n d) (-n * weight n d r / (r + 2 * d)) r := by
  have h := (((hasDerivAt_id' r).add_const (2 * d)).pow n).inv
    (pow_ne_zero _ hp.ne')
  refine h.congr_deriv ?_
  unfold weight
  cases n with
  | zero => simp
  | succ n =>
    simp only [Pi.pow_apply, Nat.succ_sub_one, pow_succ]
    field_simp
-- END READER derivative

-- BEGIN READER nonnegative
theorem nonnegative {v : ℝ → ℝ} (hp : 0 < r + 2 * d)
    (h : n * v r ≤ (r + 2 * d) * deriv v r) :
    0 ≤ deriv v r * weight n d r + v r * deriv (weight n d) r := by
  rw [(derivative n hp).deriv]
  have hw : 0 ≤ weight n d r := by unfold weight; positivity
  have hh := mul_le_mul_of_nonneg_right h hw
  field_simp
  linarith
-- END READER nonnegative

variable {a b : ℝ} {v : ℝ → ℝ}

private theorem weight_ac (n : ℕ) (ha : 0 < a) (hd : 0 ≤ d) (hb : a ≤ b) :
    AbsolutelyContinuousOnInterval (weight n d) a b := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le hb]
  apply ContDiffOn.inv
  · exact (contDiffOn_id.add contDiffOn_const).pow _
  · intro x hx
    exact pow_ne_zero n (show x + 2 * d ≠ 0 by linarith [hx.1])

-- BEGIN READER translated
theorem translated (ha : 0 < a) (hd : 0 ≤ d) (hb : a ≤ b)
    (hv : AbsolutelyContinuousOnInterval v a b)
    (h : ∀ᵐ r : ℝ, r ∈ Icc a b → n * v r ≤ (r + 2 * d) * deriv v r) :
    v a / (a + 2 * d) ^ n ≤ v b / (b + 2 * d) ^ n := by
  have hw := weight_ac n ha hd hb
  rw [div_eq_mul_inv, div_eq_mul_inv, ← sub_nonneg]
  change 0 ≤ v b * weight n d b - v a * weight n d a
  rw [← hv.integral_deriv_mul_eq_sub hw]
  apply intervalIntegral.integral_nonneg_of_ae_restrict hb
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [h] with r hr hmem
  exact nonnegative (by linarith [hmem.1]) (hr hmem)
-- END READER translated

/-- The polar flux input, including the derivative identification. -/
def OnTail (v : ℝ → ℝ) (n : ℕ) (a C K : ℝ) : Prop :=
  (∀ b, a ≤ b → AbsolutelyContinuousOnInterval v a b) ∧
    ∀ᵐ r : ℝ, a ≤ r → ∃ B I J, Flux n r C K (v r) (deriv v r) B I J

-- BEGIN READER volume_bound
theorem volume_bound (ha : 2 ≤ a) (hk : 0 ≤ K) (hc : 2 * C ≤ d)
    (hd : 4 * K ≤ d) (ht : 2 * d ≤ a) (h : OnTail v n a C K) (h₂ : 0 ≤ v b) (hb : a ≤ b) :
    v a / (a + 2 * d) ^ n ≤ v b / b ^ n := by
  have h₀ : 0 ≤ d := by linarith
  have h₁ : 0 < b := by linarith
  apply le_trans _ (div_le_div_of_nonneg_left h₂ (by positivity)
    (pow_le_pow_left₀ h₁.le (show b ≤ b + 2 * d by linarith) n))
  apply translated (by linarith) h₀ hb (h.1 b hb)
  filter_upwards [h.2] with r hr hr'
  obtain ⟨_, _, _, hf⟩ := hr hr'.1
  exact translated_flux (ha.trans hr'.1) hc hk hd (ht.trans hr'.1) hf
-- END READER volume_bound

-- BEGIN READER positive_limit
theorem positive_limit {L : ℝ} (ha : 2 ≤ a) (hk : 0 ≤ K) (hc : 2 * C ≤ d)
    (hd : 4 * K ≤ d) (ht : 2 * d ≤ a) (h : OnTail v n a C K)
    (hv : ∀ r, a ≤ r → 0 < v r)
    (hl : Tendsto (fun r => v r / r ^ n) atTop (𝓝 L)) : 0 < L := by
  have h₀ : 0 < a + 2 * d := by linarith
  have hh := div_pos (hv a le_rfl) (pow_pos h₀ n)
  apply hh.trans_le (ge_of_tendsto hl ?_)
  filter_upwards [eventually_ge_atTop a] with b hb
  exact volume_bound ha hk hc hd ht h (hv b hb).le hb
-- END READER positive_limit

end RicciFlow.Geometry.ExpanderRadius
