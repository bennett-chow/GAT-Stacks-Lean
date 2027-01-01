/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Relative curvature on a flying wing

The growth comparison uses the two rays in a separated limit.
The Wronskian estimate for a positive function of arclength has
an error independent of the length of the interval. The final
identities describe the two by two block in the limiting operator.
The geometric reduction and the translated limit are separate.
-/

open Real Set

namespace RicciFlow.Geometry.WingProfile

-- BEGIN READER growth
theorem growth {a b c C : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 0 ≤ t → c * exp (a * t) ≤ C * exp (b * t)) : a ≤ b := by
  have h0 : c ≤ C := by simpa using h 0 le_rfl
  by_contra! hlt
  have hpos : 0 < C := hc.trans_le h0
  let t := (C / c + 1) / (a - b)
  have ht : 0 < t := div_pos (by positivity) (sub_pos.mpr hlt)
  have he : c * exp ((a - b) * t) ≤ C := by
    rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
    exact h t ht.le
  have eq : (a - b) * t = C / c + 1 := by
    unfold t
    field_simp
  rw [eq] at he
  have hlow := mul_le_mul_of_nonneg_left (add_one_le_exp (C / c + 1)) hc.le
  rw [mul_add, mul_add, mul_div_cancel₀ _ hc.ne'] at hlow
  linarith
-- END READER growth

-- BEGIN READER direction
theorem direction {q r l c C : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hsep : l ^ 2 = r * (1 - r))
    (hf : ∀ t : ℝ, 0 ≤ t → exp (-r * t) ≤ C * exp (-(q ^ 2) * t))
    (hr : ∀ t : ℝ, 0 ≤ t → c * exp ((r ^ 2 + l ^ 2) * t) ≤
      C * exp ((q * √(r ^ 2 + l ^ 2)) * t)) : r = q ^ 2 := by
  have h1 : -r ≤ -(q ^ 2) := growth zero_lt_one (by simpa using hf)
  have h2 := growth hc hr
  rw [show r ^ 2 + l ^ 2 = r by linarith] at h2
  have hpos : 0 < r := by nlinarith
  have he := Real.sq_sqrt hpos.le
  have hh : √r ≤ q := le_of_mul_le_mul_right
    (by linarith : √r * √r ≤ q * √r) (Real.sqrt_pos.2 hpos)
  nlinarith [Real.sqrt_nonneg r]
-- END READER direction

/-- Difference of the two cross products for v and the comparison solution. -/
noncomputable def wr (v u : ℝ → ℝ) (c t : ℝ) : ℝ :=
  u t * cosh (c * t) - v t * (c * sinh (c * t))

-- BEGIN READER wr_rate
theorem wr_rate {v u : ℝ → ℝ} {t z : ℝ} (hv : HasDerivAt v (u t) t)
    (hu : HasDerivAt u z t) (c : ℝ) :
    HasDerivAt (wr v u c) ((z - c ^ 2 * v t) * cosh (c * t)) t := by
  have h := (hasDerivAt_id' t).const_mul c
  have h1 := (hasDerivAt_cosh (c * t)).comp t h
  have h2 := (hasDerivAt_sinh (c * t)).comp t h
  convert (hu.mul h1).sub (hv.mul (h2.const_mul c)) using 1
  · rfl
  simp only [Function.comp_apply]
  ring
-- END READER wr_rate

-- BEGIN READER wr_point
theorem wr_point {L : ℝ} (hL : 0 < L) (v u z : ℝ → ℝ) (h0 : u 0 = 0)
    (hv : ∀ t ∈ Icc 0 L, HasDerivAt v (u t) t)
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (z t) t) (c : ℝ) :
    ∃ t ∈ Ioo 0 L, wr v u c L = (z t - c ^ 2 * v t) * cosh (c * t) * L := by
  have h := fun t ht => wr_rate (hv t ht) (hu t ht) c
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (wr v u c)
    (fun t => (z t - c ^ 2 * v t) * cosh (c * t)) hL
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  have hw : wr v u c 0 = 0 := by simp [wr, h0]
  rw [hw, sub_zero, sub_zero, eq_div_iff hL.ne'] at he
  exact ⟨t, ht, he.symm⟩
-- END READER wr_point

-- BEGIN READER sandwich
theorem sandwich {L a b : ℝ} (hL : 0 < L) (v u z : ℝ → ℝ) (h0 : u 0 = 0)
    (hp : 0 < v L) (hv : ∀ t ∈ Icc 0 L, HasDerivAt v (u t) t)
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (z t) t)
    (hz : ∀ t ∈ Ioo 0 L, a ^ 2 * v t ≤ z t ∧ z t ≤ b ^ 2 * v t) :
    a * tanh (a * L) ≤ u L / v L ∧ u L / v L ≤ b * tanh (b * L) := by
  obtain ⟨t, ht, h1⟩ := wr_point hL v u z h0 hv hu a
  obtain ⟨s, hs, h2⟩ := wr_point hL v u z h0 hv hu b
  have ha : 0 ≤ wr v u a L := h1.symm ▸
    mul_nonneg (mul_nonneg (sub_nonneg.2 (hz t ht).1) (cosh_pos _).le) hL.le
  have hb : wr v u b L ≤ 0 := h2.symm ▸
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hz s hs).2) (cosh_pos _).le) hL.le
  unfold wr at ha hb
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  have hpa := cosh_pos (a * L)
  have hpb := cosh_pos (b * L)
  constructor <;> field_simp <;> linarith
-- END READER sandwich

-- BEGIN READER model_rate
theorem model_rate (L c : ℝ) :
    HasDerivAt (fun a => a * tanh (a * L))
      (sinh (c * L) / cosh (c * L) + c * L / cosh (c * L) ^ 2) c := by
  have h := (hasDerivAt_id' c).mul_const L
  have h1 := (hasDerivAt_cosh (c * L)).comp c h
  have h2 := (hasDerivAt_sinh (c * L)).comp c h
  have hc := cosh_pos (c * L)
  simp_rw [tanh_eq_sinh_div_cosh]
  convert (hasDerivAt_id' c).mul (h2.div h1 hc.ne') using 1
  · rfl
  simp only [Function.comp_apply, Pi.div_apply, one_mul]
  field_simp
  linear_combination -c * L * cosh_sq_sub_sinh_sq (c * L)
-- END READER model_rate

-- BEGIN READER model_bound
theorem model_bound {x : ℝ} (hx : 0 ≤ x) :
    sinh x / cosh x + x / cosh x ^ 2 ≤ 2 := by
  have h := cosh_pos x
  have h1 := one_le_cosh x
  have h2 := self_le_sinh_iff.mpr hx
  have h3 : sinh x ≤ cosh x := by nlinarith [cosh_sq_sub_sinh_sq x]
  have a : sinh x / cosh x ≤ 1 := (div_le_one h).mpr h3
  have b : x / cosh x ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
  linarith
-- END READER model_bound

-- BEGIN READER uniform_step
theorem uniform_step {a b L : ℝ} (ha : 0 ≤ a) (hab : a < b) (hL : 0 ≤ L) :
    b * tanh (b * L) - a * tanh (a * L) ≤ 2 * (b - a) := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun x => x * tanh (x * L))
    (fun x => sinh (x * L) / cosh (x * L) + x * L / cosh (x * L) ^ 2) hab
    (fun x _ => (model_rate L x).continuousAt.continuousWithinAt)
    (fun x _ => model_rate L x)
  apply (div_le_iff₀ (sub_pos.mpr hab)).mp
  rw [← he]
  exact model_bound (mul_nonneg (ha.trans hc.1.le) hL)
-- END READER uniform_step

-- BEGIN READER uniform
theorem uniform {L k ε : ℝ} (hL : 0 < L) (he : 0 < ε) (hek : ε < k)
    (v u z : ℝ → ℝ) (h0 : u 0 = 0) (hp : 0 < v L)
    (hv : ∀ t ∈ Icc 0 L, HasDerivAt v (u t) t)
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (z t) t)
    (hz : ∀ t ∈ Ioo 0 L, (k - ε) ^ 2 * v t ≤ z t ∧ z t ≤ (k + ε) ^ 2 * v t) :
    |u L / v L - k * tanh (k * L)| ≤ 2 * ε := by
  obtain ⟨ha, hb⟩ := sandwich hL v u z h0 hp hv hu hz
  have h1 := uniform_step (sub_nonneg.mpr hek.le) (sub_lt_self k he) hL.le
  have h2 := uniform_step (he.trans hek).le (lt_add_of_pos_right k he) hL.le
  rw [abs_le]
  constructor <;> linarith
-- END READER uniform

-- BEGIN READER determinant
theorem determinant (q b t : ℝ) :
    q ^ 2 / 2 * (b ^ 2 / 2) - (-q * b * tanh t / 2) ^ 2 =
      q ^ 2 * b ^ 2 / (4 * cosh t ^ 2) := by
  have h := cosh_pos t
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination 4 * q ^ 2 * b ^ 2 * cosh_sq_sub_sinh_sq t
-- END READER determinant

-- BEGIN READER gap
theorem gap {q b : ℝ} (hq : 0 < q) (hb : 0 < b) (hu : q ^ 2 + b ^ 2 = 1) (t : ℝ) :
    0 ≤ 1 - 4 * q ^ 2 * b ^ 2 / cosh t ^ 2 ∧ 1 - 4 * q ^ 2 * b ^ 2 / cosh t ^ 2 < 1 := by
  have hp := cosh_pos t
  have h : 4 * q ^ 2 * b ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (q ^ 2 - b ^ 2), congrArg (· ^ 2) hu]
  refine ⟨sub_nonneg.mpr ((div_le_one (by positivity)).mpr ?_), sub_lt_self _ (by positivity)⟩
  nlinarith [one_le_cosh t]
-- END READER gap

-- BEGIN READER roots
theorem roots {q b t d : ℝ} (hu : q ^ 2 + b ^ 2 = 1)
    (hd : d ^ 2 = 1 - 4 * q ^ 2 * b ^ 2 / cosh t ^ 2) (x : ℝ) :
    (x - q ^ 2 / 2) * (x - b ^ 2 / 2) - (-q * b * tanh t / 2) ^ 2 =
      (x - (1 + d) / 4) * (x - (1 - d) / 4) := by
  linear_combination determinant q b t + hd / 16 - x / 2 * hu
-- END READER roots

end RicciFlow.Geometry.WingProfile
