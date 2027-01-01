/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The sharp rate inequality for a pair with nonincreasing distance

Two positive real numbers A and B give the directed jump rates multiplied
by the squared distance. C is the rate of decrease of that square.
The scalar inequality at zero separation parameter δ suffices for all
parameters in [0,1]. The translation parameter is unrestricted.
The passage between this calculus statement and metric flows is in the book.
-/

noncomputable section
open Real Set MeasureTheory Filter Topology

namespace RicciFlow.Bamler.PairRate

/-- Exponential integral on the unit interval. -/
def Z (u : ℝ) := ∫ t : ℝ in 0..1, exp (u * t)

/-- First moment before normalization. -/
def M (u : ℝ) := ∫ t : ℝ in 0..1, t * exp (u * t)

/-- Second moment before normalization. -/
def N (u : ℝ) := ∫ t : ℝ in 0..1, t ^ 2 * exp (u * t)

/-- A quadratic perturbation of the exponent. -/
def W (u v : ℝ) := ∫ t : ℝ in 0..1, exp (u * t - v * t ^ 2)

/-- Loss computed at a contact with the two-function barrier. -/
def cost (A B δ x z : ℝ) :=
  (1 + δ) * (A * W (x * (1 + δ) + z) (2 * x * δ) +
    B * W (x * (1 + δ) - z) (2 * x * δ))

private theorem iz (u : ℝ) :
    IntervalIntegrable (fun t => exp (u * t)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

private theorem im (u : ℝ) :
    IntervalIntegrable (fun t => t * exp (u * t)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

private theorem in₂ (u : ℝ) :
    IntervalIntegrable (fun t => t ^ 2 * exp (u * t)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

-- BEGIN READER moments
theorem moments (u : ℝ) :
    u * Z u = exp u - 1 ∧ u * M u = exp u - Z u ∧ u * N u = exp u - 2 * M u := by
  have h (t : ℝ) := ((hasDerivAt_id' t).const_mul u).exp
  have h₀ (t : ℝ) : HasDerivAt (fun r => exp (u * r)) (u * exp (u * t)) t := by
    convert h t using 1
    ring
  have h₁ (t : ℝ) : HasDerivAt (fun r => r * exp (u * r))
      (exp (u * t) + u * (t * exp (u * t))) t := by
    convert (hasDerivAt_id' t).mul (h₀ t) using 1
    ring
  have h₂ (t : ℝ) : HasDerivAt (fun r => r ^ 2 * exp (u * r))
      (2 * (t * exp (u * t)) + u * (t ^ 2 * exp (u * t))) t := by
    convert (hasDerivAt_pow 2 t).mul (h₀ t) using 1
    norm_num
    ring
  have b₀ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h₀ t) ((iz u).const_mul u)
  have b₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h₁ t) ((iz u).add ((im u).const_mul u))
  have b₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h₂ t) (((im u).const_mul 2).add ((in₂ u).const_mul u))
  rw [intervalIntegral.integral_add (iz u) ((im u).const_mul u)] at b₁
  rw [intervalIntegral.integral_add ((im u).const_mul 2) ((in₂ u).const_mul u)] at b₂
  simp only [intervalIntegral.integral_const_mul, mul_zero, one_mul, mul_one,
    exp_zero, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at b₀ b₁ b₂
  unfold Z M N
  constructor
  · exact b₀
  constructor <;> linarith
-- END READER moments

-- BEGIN READER tangent
theorem tangent (u v w : ℝ) :
    Z u + (v - u) * M u - w * N u ≤ W v w := by
  unfold W Z M N
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (iz u) ((im u).const_mul (v - u)),
    ← intervalIntegral.integral_sub ((iz u).add ((im u).const_mul (v - u)))
      ((in₂ u).const_mul w)]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (((iz u).add ((im u).const_mul (v - u))).sub ((in₂ u).const_mul w))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  intro t _
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (v * t - w * t ^ 2 - u * t)) (exp_pos (u * t)).le
  rw [← Real.exp_add, add_sub_cancel] at h
  linarith
-- END READER tangent

private theorem zero : Z 0 = 1 ∧ M 0 = 1 / 2 ∧ N 0 = 1 / 3 := by
  have h : Z 0 = 1 := by simp [Z, intervalIntegral.integral_const]
  have hi (t : ℝ) : HasDerivAt (fun r => r ^ 3 / 3) (t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).div_const 3 using 1
    norm_num
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hi t)
    (show IntervalIntegrable (fun t : ℝ => t ^ 2) volume 0 1 from
      Continuous.intervalIntegrable (by fun_prop) 0 1)
  have h₂ := (moments 0).2.2
  simp only [zero_mul, exp_zero] at h₂
  refine ⟨h, by linarith, ?_⟩
  simpa [N] using hh


private theorem positive_of_slope {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h₀ : f 0 = 0) (h : ∀ t, HasDerivAt f (f' t) t)
    (h' : ∀ t ∈ Icc 0 b, 0 ≤ f' t) : 0 ≤ f b := by
  have hd : Differentiable ℝ f := fun x => (h x).differentiableAt
  have hm : MonotoneOn f (Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
      hd.differentiableOn
    intro y hy
    rw [(h y).deriv]
    exact h' y (interior_subset hy)
  simpa only [h₀] using hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb

private def cubic (a b c d y : ℝ) := a * y ^ 3 + b * y ^ 2 + c * y + d

private theorem dc (a b c d y : ℝ) :
    HasDerivAt (cubic a b c d) (3 * a * y ^ 2 + 2 * b * y + c) y := by
  convert ((((hasDerivAt_pow 3 y).const_mul a).add
    ((hasDerivAt_pow 2 y).const_mul b)).add ((hasDerivAt_id' y).const_mul c)).add_const d using 1
  · rfl
  norm_num
  ring


private def polyExp (a b c d e f g h y : ℝ) :=
  cubic a b c d y * exp y + cubic e f g h y

private theorem dp (a b c d e f g h y : ℝ) :
    HasDerivAt (polyExp a b c d e f g h)
      (polyExp a (3 * a + b) (2 * b + c) (c + d) 0 (3 * e) (2 * f) g y) y := by
  convert ((dc a b c d y).mul (hasDerivAt_exp y)).add (dc e f g h y) using 1
  all_goals first | rfl | (unfold polyExp cubic; ring)

private theorem fp {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (3 * y ^ 3 - 26 * y ^ 2 + 100 * y - 160) * exp y + 6 * y ^ 2 + 60 * y + 160 := by
  have aux := positive_of_slope hy (f := polyExp 3 (-26) 100 (-160) 0 6 60 160)
    (by norm_num [polyExp, cubic]) (dp _ _ _ _ _ _ _ _) (by
      intro t ht
      apply positive_of_slope ht.1 (by norm_num [polyExp, cubic]) (dp _ _ _ _ _ _ _ _)
      intro u hu
      apply positive_of_slope hu.1 (by norm_num [polyExp, cubic]) (dp _ _ _ _ _ _ _ _)
      intro v hv
      unfold polyExp cubic
      have hh : 0 ≤ (3 * v ^ 3 + v ^ 2 - 2 * v + 2) * exp v :=
        mul_nonneg (by nlinarith [pow_nonneg hv.1 3, sq_nonneg (v - 1)]) (exp_pos _).le
      linarith only [hh])
  unfold polyExp cubic at aux
  linarith only [aux]

private theorem gp {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 3) :
    0 ≤ (-6 * y ^ 2 + 60 * y - 160) * exp y + 3 * y ^ 3 + 26 * y ^ 2 +
      100 * y + 160 := by
  have aux := positive_of_slope hy.1 (f := polyExp 0 (-6) 60 (-160) 3 26 100 160)
    (by norm_num [polyExp, cubic]) (dp _ _ _ _ _ _ _ _) (by
      intro t ht
      apply positive_of_slope ht.1 (by norm_num [polyExp, cubic]) (dp _ _ _ _ _ _ _ _)
      intro u hu
      apply positive_of_slope hu.1 (by norm_num [polyExp, cubic]) (dp _ _ _ _ _ _ _ _)
      intro v hv
      have hh : -16 ≤ (-6 * v ^ 2 + 24 * v - 16) * exp v := by
        rcases le_total v 1 with h | h
        · have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-v)) (exp_pos v).le
          rw [← exp_add, neg_add_cancel, exp_zero] at he
          have he' := mul_le_mul_of_nonneg_right
            (mul_nonneg hv.1 (sub_nonneg.mpr h)) (exp_pos v).le
          linarith only [he, he', mul_nonneg hv.1 (exp_pos v).le]
        · have h₃ : v ≤ 3 := hv.2.trans (hu.2.trans (ht.2.trans hy.2))
          have hb : 0 ≤ -6 * v ^ 2 + 24 * v - 16 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₃)]
          exact le_trans (by norm_num : (-16 : ℝ) ≤ 0) (mul_nonneg hb (exp_pos v).le)
      unfold polyExp cubic
      linarith only [hh])
  unfold polyExp cubic at aux
  linarith only [aux]


-- BEGIN READER moment_support
theorem moment_support {y : ℝ} (hy : -3 ≤ y) :
    80 * N y ≤ 60 * M y + 3 * (y * M y - Z y) := by
  have he : y ^ 3 * (60 * M y + 3 * (y * M y - Z y) - 80 * N y) =
      (3 * y ^ 3 - 26 * y ^ 2 + 100 * y - 160) * exp y + 6 * y ^ 2 + 60 * y + 160 := by
    obtain ⟨h₀, h₁, h₂⟩ := moments y
    linear_combination (-6 * y ^ 2 - 60 * y - 160) * h₀ +
      (3 * y ^ 3 + 60 * y ^ 2 + 160 * y) * h₁ - 80 * y ^ 2 * h₂
  rcases lt_trichotomy y 0 with h | rfl | h
  · have hgp := gp (y := -y) ⟨by linarith, by linarith⟩
    have hm := mul_nonneg (exp_pos y).le hgp
    simp only [mul_add, ← mul_assoc, mul_right_comm (exp y) _ (exp (-y)),
      ← exp_add, add_neg_cancel, exp_zero] at hm
    have hn : y ^ 3 < 0 := by nlinarith [mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero h.ne)]
    apply sub_nonneg.mp
    exact nonneg_of_mul_nonpos_right (by rw [he]; linarith only [hm]) hn
  · rw [zero.1, zero.2.1, zero.2.2]
    norm_num
  · apply sub_nonneg.mp
    exact nonneg_of_mul_nonneg_right (by rw [he]; exact fp h.le) (pow_pos h 3)
-- END READER moment_support


private theorem simple_bound (y : ℝ) : N y ≤ M y := by
  apply intervalIntegral.integral_mono_on (by norm_num) (in₂ y) (im y)
  intro t ht
  exact mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (exp_pos _).le

private theorem at_three : 2 * N (-3) ≤ M (-3) := by
  have h : exp 3 ≤ 22 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add]
    have hh := pow_le_pow_left₀ (exp_pos 1).le Real.exp_one_lt_d9.le 3
    linarith only [hh]
  have he := mul_le_mul_of_nonneg_right h (exp_pos (-3)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at he
  obtain ⟨h₀, h₁, h₂⟩ := moments (-3)
  linarith

private theorem far_integral (y k : ℝ) :
    (∫ t : ℝ in 0..1, k * (2 * (t ^ 2 * exp (y * t)) - t * exp (y * t))) =
      k * (2 * N y - M y) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((in₂ y).const_mul 2) (im y),
    intervalIntegral.integral_const_mul]
  rfl

-- BEGIN READER far_bound
theorem far_bound {y : ℝ} (hy : y ≤ -3) : 2 * N y ≤ M y := by
  set k := exp ((y + 3) / 2)
  have hi : 1 * (2 * N y - M y) ≤ k * (2 * N (-3) - M (-3)) := by
    rw [← far_integral, ← far_integral]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((((in₂ y).const_mul 2).sub (im y)).const_mul 1)
      ((((in₂ (-3)).const_mul 2).sub (im (-3))).const_mul k)
    intro t ht
    have aux : (2 * t ^ 2 - t) * exp (y * t) ≤ (2 * t ^ 2 - t) * (k * exp (-3 * t)) := by
      unfold k
      rw [← exp_add]
      rcases le_total t (1 / 2) with h | h
      · apply mul_le_mul_of_nonpos_left (exp_le_exp.mpr _) (by nlinarith [ht.1])
        nlinarith
      · apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by nlinarith)
        nlinarith
    linarith only [aux]
  linarith only [hi, mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ k from (exp_pos _).le) (sub_nonpos.mpr at_three)]
-- END READER far_bound

-- BEGIN READER balanced_moments
theorem balanced_moments {A B u v r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hm : A * M u = r) (hn : B * M v = r)
    (h : r * (u + v) ≤ A * Z u + B * Z v) :
    2 * (A * N u + B * N v) ≤ 3 * r := by
  rcases le_total u (-3) with hu | hu
  · linarith only [hm, hn, mul_le_mul_of_nonneg_left (far_bound hu) hA.le,
      mul_le_mul_of_nonneg_left (simple_bound v) hB.le]
  rcases le_total v (-3) with hv | hv
  · linarith only [hm, hn, mul_le_mul_of_nonneg_left (far_bound hv) hB.le,
      mul_le_mul_of_nonneg_left (simple_bound u) hA.le]
  linarith only [hm, hn, h, congrArg (fun z => u * z) hm, congrArg (fun z => v * z) hn,
    mul_le_mul_of_nonneg_left (moment_support hu) hA.le,
    mul_le_mul_of_nonneg_left (moment_support hv) hB.le]
-- END READER balanced_moments

-- BEGIN READER derivative
theorem derivative (u : ℝ) : HasDerivAt Z (M u) u := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t : ℝ => exp (x * t)) (F' := fun x t => t * exp (x * t))
    (μ := volume) (a := 0) (b := 1) (bound := fun _ => exp (|u| + 1))
    (Iio_mem_nhds (show u < |u| + 1 by linarith [le_abs_self u]))
    (Eventually.of_forall (fun x => Continuous.aestronglyMeasurable (by fun_prop)))
    (iz u) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall (by
      intro t ht x hx
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      change x < |u| + 1 at hx
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht.1 (exp_pos _))]
      apply le_trans (mul_le_of_le_one_left (exp_pos _).le ht.2)
      apply exp_le_exp.mpr
      exact le_trans (mul_le_mul_of_nonneg_right hx.le ht.1.le)
        (mul_le_of_le_one_right (by positivity) ht.2)))
    intervalIntegrable_const (Eventually.of_forall (by
      intro t _ x _
      convert ((hasDerivAt_id' x).mul_const t).exp using 1
      ring))
  exact h.2
-- END READER derivative

private theorem zpos (u : ℝ) : 0 ≤ Z u := by
  exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => (exp_pos _).le)

private theorem growth {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 12 ≤ Z u := by
  have hi : u ^ 2 / 4 * N 0 ≤ Z u := by
    unfold N
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((in₂ 0).const_mul (u ^ 2 / 4)) (iz u)
    intro t ht
    simp only [zero_mul, exp_zero, mul_one]
    have hh : 0 ≤ u * t / 2 := by have := ht.1; positivity
    have h := pow_le_pow_left₀ hh
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (u * t / 2))) 2
    rw [sq (exp _), ← exp_add, add_halves] at h
    linarith only [h]
  rw [zero.2.2] at hi
  linarith

private theorem cap {u x a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hu : x ≤ u) (h : a * Z u ≤ a + b + 8 * x) :
    u ≤ a + b + 120 / a + 120 / b := by
  have h₀ := hx.trans hu
  have h₁ : 0 < 120 / a := by positivity
  have h₂ : 0 < 120 / b := by positivity
  rcases le_total u (120 / a) with hl | hl
  · linarith
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hl) h₀
  linarith only [h, hh, hu, ha, hb, h₁, h₂, mul_le_mul_of_nonneg_left (growth h₀) ha.le]

/-- The linear cost of smoothing is subtracted before minimizing. -/
def objective (A B x z : ℝ) := A * Z (x + z) + B * Z (x - z) - 8 * x

-- BEGIN READER minimizer
theorem minimizer {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ x z : ℝ, 0 ≤ x ∧ ∀ y w : ℝ, 0 ≤ y → objective A B x z ≤ objective A B y w := by
  let R := A + B + 120 / A + 120 / B
  let K := Icc (0 : ℝ) R ×ˢ Icc (-R) R
  have hr : 0 ≤ R := by unfold R; positivity
  have h₀ : ((0, 0) : ℝ × ℝ) ∈ K :=
    ⟨⟨le_rfl, hr⟩, neg_nonpos.mpr hr, hr⟩
  have hc : Continuous Z := continuous_iff_continuousAt.mpr fun x => (derivative x).continuousAt
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨x,z⟩, hm, ho⟩ := hk.exists_isMinOn ⟨_, h₀⟩
    (show ContinuousOn (fun t : ℝ × ℝ => objective A B t.1 t.2) K by
      unfold objective
      fun_prop)
  refine ⟨x, z, hm.1.1, fun y w hy => ?_⟩
  have hz := ho h₀
  change objective A B x z ≤ objective A B 0 0 at hz
  have hz₀ : objective A B 0 0 = A + B := by simp [objective, zero.1]
  rcases le_total (objective A B 0 0) (objective A B y w) with hh | hh
  · exact hz.trans hh
  refine ho (a := (y,w)) ?_
  rw [hz₀] at hh
  unfold objective at hh
  rcases le_total 0 w with hw | hw
  · have h : y + w ≤ R := cap hA hB hy (by linarith)
      (by linarith [mul_nonneg hB.le (zpos (y - w))])
    exact ⟨⟨hy, by linarith⟩, by dsimp; linarith, by dsimp; linarith⟩
  · have h : y - w ≤ B + A + 120 / B + 120 / A := cap hB hA hy (by linarith)
      (by linarith [mul_nonneg hA.le (zpos (y + w))])
    unfold K R
    exact ⟨⟨hy, by linarith⟩, by dsimp; linarith, by dsimp; linarith⟩
-- END READER minimizer


-- BEGIN READER balance
theorem balance {A B x z : ℝ} (hx : 0 ≤ x)
    (ho : ∀ y w : ℝ, 0 ≤ y → objective A B x z ≤ objective A B y w) :
    A * M (x + z) = B * M (x - z) ∧
    4 ≤ A * M (x + z) ∧ A * M (x + z) * x = 4 * x := by
  have hd : HasDerivAt (fun w => objective A B x w)
      (A * M (x + z) - B * M (x - z)) z := by
    have h₁ := (derivative (x + z)).comp z ((hasDerivAt_id' z).const_add x)
    have h₂ := (derivative (x - z)).comp z ((hasDerivAt_id' z).const_sub x)
    convert ((h₁.const_mul A).add (h₂.const_mul B)).sub_const (8 * x) using 1
    all_goals first | rfl | ring
  have hv : IsLocalMin (fun w => objective A B x w) z :=
    Eventually.of_forall (fun w => ho x w hx)
  have he := sub_eq_zero.mp (hv.hasDerivAt_eq_zero hd)
  have hd' : HasDerivAt (fun y => objective A B y z)
      (A * M (x + z) + B * M (x - z) - 8) x := by
    have h₁ := (derivative (x + z)).comp x ((hasDerivAt_id' x).add_const z)
    have h₂ := (derivative (x - z)).comp x ((hasDerivAt_id' x).sub_const z)
    convert ((h₁.const_mul A).add (h₂.const_mul B)).sub
      ((hasDerivAt_id' x).const_mul 8) using 1
    all_goals first | rfl | ring
  refine ⟨he, ?_⟩
  rcases hx.eq_or_lt with h | h
  · have hn : 0 ≤ A * M (x + z) + B * M (x - z) - 8 := by
      apply ge_of_tendsto hd'.tendsto_slope_zero_right
      filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      exact mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr
        (ho (x + t) z (add_nonneg hx ht.le)))
    exact ⟨by linarith, by rw [← h, mul_zero, mul_zero]⟩
  · have hv' : IsLocalMin (fun y => objective A B y z) x := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact ho y z (le_of_lt hy)
    have eq : A * M (x + z) = 4 := by linarith [hv'.hasDerivAt_eq_zero hd']
    simp only [eq, le_refl, and_self]
-- END READER balance


private theorem lower {A B C u v r : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hm : A * M u = r) (hn : B * M v = r)
    (h : C + r * (u + v) ≤ A * Z u + B * Z v)
    (h₂ : 2 * (A * N u + B * N v) ≤ 3 * r)
    {δ x : ℝ} (hd : 0 ≤ δ) (hx : 0 ≤ x) (z : ℝ) :
    C + x * (2 - δ) * r ≤ A * W (x * (1 + δ) + z) (2 * x * δ) +
      B * W (x * (1 + δ) - z) (2 * x * δ) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (tangent u (x * (1 + δ) + z) (2 * x * δ)) hA.le
  have h₃ := mul_le_mul_of_nonneg_left
    (tangent v (x * (1 + δ) - z) (2 * x * δ)) hB.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hx hd)
  linear_combination h + h₁ + h₃ + h₄ - (x * (1 + δ) + z - u) * hm -
    (x * (1 + δ) - z - v) * hn

-- BEGIN READER rate_bound
theorem rate_bound {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C)
    (h : ∀ x z : ℝ, 0 ≤ x → C + 8 * x ≤ A * Z (x + z) + B * Z (x - z))
    {δ x : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1) (hx : 0 ≤ x) (z : ℝ) :
    C + 8 * x ≤ cost A B δ x z := by
  obtain ⟨y, w, hy, ho⟩ := minimizer hA hB
  obtain ⟨he, hr, hc⟩ := balance hy ho
  let r := A * M (y + w)
  have h₀ : C + r * (y + w + (y - w)) ≤ A * Z (y + w) + B * Z (y - w) := by
    unfold r
    linarith only [h y w hy, hc]
  have hb := balanced_moments hA hB rfl he.symm (by linarith only [h₀, hC])
  have hl := lower hA hB rfl he.symm h₀ hb hd.1 hx z
  unfold cost
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by linarith [hd.1]))
  have he' := mul_le_mul_of_nonneg_left hr
    (mul_nonneg hx (show 0 ≤ 2 - δ by linarith [hd.2]))
  have h₁ := mul_le_mul_of_nonneg_left he' (show 0 ≤ 1 + δ by linarith [hd.1])
  have h₂ := mul_nonneg (mul_nonneg hx hd.1) (sub_nonneg.mpr hd.2)
  linarith only [h₁, h₂, mul_nonneg hd.1 hC]
-- END READER rate_bound

/-- The limiting contact test characterizes the entire family of scalar inequalities. -/
-- BEGIN READER rate_iff
theorem rate_iff {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C) :
    (∀ δ x z : ℝ, δ ∈ Icc (0 : ℝ) 1 → 0 ≤ x → C + 8 * x ≤ cost A B δ x z) ↔
    (∀ x z : ℝ, 0 ≤ x → C + 8 * x ≤ A * Z (x + z) + B * Z (x - z)) := by
  constructor
  · intro h x z hx
    simpa [cost, W, Z] using h 0 x z (by norm_num) hx
  · exact fun h _ _ z hd hx => rate_bound hA hB hC h hd hx z
-- END READER rate_iff


private theorem iw (u v : ℝ) :
    IntervalIntegrable (fun t => exp (u * t - v * t ^ 2)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

private theorem tangent_one (v w : ℝ) : exp 1 * (v / 2 - w / 3) ≤ W v w := by
  have hi : exp 1 * (v * M 0 - w * N 0) ≤ W v w := by
    unfold N M W
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((im 0).const_mul v) ((in₂ 0).const_mul w),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((((im 0).const_mul v).sub ((in₂ 0).const_mul w)).const_mul (exp 1)) (iw v w)
    intro t _
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (v * t - w * t ^ 2 - 1)) (exp_pos 1).le
    rw [← exp_add, add_sub_cancel, sub_add_cancel] at h
    simpa only [zero_mul, exp_zero, mul_one] using h
  rw [zero.2.1, zero.2.2] at hi
  linarith

/-- The ordinary single-test condition holds with directed rates 9/4 at unit distance. -/
-- BEGIN READER static_single
theorem static_single {x : ℝ} (hx : 0 ≤ x) (z : ℝ) :
    8 * x ≤ cost (9 / 4) (9 / 4) 1 x z := by
  unfold cost
  linarith only [tangent_one (x * (1 + 1) + z) (2 * x * 1),
    tangent_one (x * (1 + 1) - z) (2 * x * 1),
    mul_le_mul_of_nonneg_right (show 8 / 3 ≤ exp 1 by linarith [exp_one_gt_d9]) hx]
-- END READER static_single

/-- The limiting power test already fails at unit scale without any tilt. -/
-- BEGIN READER static_failure
theorem static_failure : cost (9 / 4) (9 / 4) 0 1 0 < 8 := by
  have h := (moments 1).1
  have hh : W 1 0 = Z 1 := by simp [Z, W]
  norm_num [cost, hh]
  linarith [exp_one_lt_d9]
-- END READER static_failure


private def f (x δ t : ℝ) := exp (x * t * (1 + δ * (1 - 2 * t)))

private def df (x δ t : ℝ) := x * t * (1 - 2 * t) * f x δ t

private theorem dint {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun δ => ∫ t : ℝ in 0..1, f x δ t)
      (∫ t : ℝ in 0..1, df x 1 t) 1 := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f x) (F' := df x) (μ := volume) (a := 0) (b := 1)
    (bound := fun _ => x * exp (3 * x))
    (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
    (Eventually.of_forall (fun δ => Continuous.aestronglyMeasurable (by unfold f; fun_prop)))
    (Continuous.intervalIntegrable (by unfold f; fun_prop) 0 1)
    (Continuous.aestronglyMeasurable (by unfold df f; fun_prop))
    (Eventually.of_forall (by
      intro t ht δ hd
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht₀ := mul_nonneg hx ht.1.le
      have ht₁ := mul_le_of_le_one_right hx ht.2
      have ha : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hb : 1 + δ * (1 - 2 * t) ≤ 3 := by nlinarith [hd.1, hd.2, ht.1]
      unfold df f
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ht₀, abs_of_pos (exp_pos _)]
      apply mul_le_mul ((mul_le_of_le_one_right ht₀ ha).trans ht₁) _ (exp_pos _).le hx
      apply exp_le_exp.mpr
      linarith only [ht₁, mul_le_mul_of_nonneg_left hb ht₀]))
    intervalIntegrable_const (Eventually.of_forall (by
      intro t _ δ _
      have hd := (((hasDerivAt_id' δ).mul_const (1 - 2 * t)).const_add 1).const_mul (x * t)
      unfold df f
      convert hd.exp using 1
      ring))
  exact h.2

/-- Symmetric profile at zero tilt. -/
def symmetric (x δ : ℝ) := (1 + δ) * ∫ t : ℝ in 0..1, f x δ t

-- BEGIN READER symmetric_cost
theorem symmetric_cost (a x δ : ℝ) :
    cost (a / 2) (a / 2) δ x 0 = a * symmetric x δ := by
  have h : W (x * (1 + δ)) (2 * x * δ) = ∫ t : ℝ in 0..1, f x δ t := by
    unfold W f
    apply intervalIntegral.integral_congr
    intro t _
    apply congrArg Real.exp
    ring
  simp only [cost, symmetric, add_zero, sub_zero, h]
  ring
-- END READER symmetric_cost

-- BEGIN READER endpoint
theorem endpoint {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (symmetric x) 1 1 := by
  have ht (t : ℝ) : HasDerivAt (fun r => r * f x 1 r)
      (f x 1 t + 2 * df x 1 t) t := by
    have hi := hasDerivAt_id' t
    have hu := ((((hi.const_mul 2).const_sub 1).const_mul 1).const_add 1)
    unfold df f
    convert hi.mul (((hi.const_mul x).mul hu).exp) using 1
    all_goals first | rfl | (simp only [Pi.mul_apply]; ring)
  have hi : IntervalIntegrable (f x 1) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) 0 1
  have hj : IntervalIntegrable (df x 1) volume 0 1 :=
    Continuous.intervalIntegrable (by unfold df f; fun_prop) 0 1
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t)
    (hi.add (hj.const_mul 2))
  rw [intervalIntegral.integral_add hi (hj.const_mul 2), intervalIntegral.integral_const_mul,
    show f x 1 1 = 1 by unfold f; ring_nf; exact exp_zero, zero_mul, sub_zero, one_mul] at hf
  convert ((hasDerivAt_id' (1 : ℝ)).const_add 1).mul (dint hx) using 1
  all_goals first | rfl | linarith only [hf]
-- END READER endpoint


/-- For two orientations the crossed inequalities control the sum of the two costs. -/
-- BEGIN READER crossed
theorem crossed {a b c d p q m : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q = p ∨ q = 1 - p)
    (ha : m ≤ p * a + (1 - p) * d) (ha' : m ≤ (1 - p) * a + p * d)
    (hb : m ≤ p * c + (1 - p) * b) (hb' : m ≤ (1 - p) * c + p * b) :
    2 * m ≤ (p * a + (1 - p) * b) + (q * c + (1 - q) * d) := by
  rcases hq with rfl | rfl
  · linarith only [ha, hb]
  have h₁ : 2 * m ≤ a + d := by linarith only [ha, ha']
  have h₂ : 2 * m ≤ c + b := by linarith only [hb, hb']
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp.2)]
-- END READER crossed

private theorem average {ι : Type*} [Fintype ι] [Nontrivial ι] {m : ℝ} (f : ι → ℝ)
    (h : ∀ i j, i ≠ j → 2 * m ≤ f i + f j) : Fintype.card ι * m ≤ ∑ i, f i := by
  classical
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  have hi (i : ι) :
      Fintype.card ι * (2 * m - f i) ≤ (∑ j, f j) + (2 * m - 2 * f i) := by
    calc
      _ = ∑ _j : ι, (2 * m - f i) := by simp [mul_sub]
      _ ≤ ∑ j : ι, (f j + if j = i then 2 * m - 2 * f i else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases he : j = i
        · simp only [he, ↓reduceIte]
          linarith
        · rw [ite_eq_right he]
          linarith only [h i j (Ne.symm he)]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
  linarith only [hs]

/-- The finite cube reduction only needs the two estimates for each crossed pair.
The functions being integrated can be arbitrary. -/
-- BEGIN READER cube
theorem cube {ι : Type*} [Fintype ι] [Nontrivial ι] {m : ℝ} (a b p : ι → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1)
    (hq : ∀ i j, p j = p i ∨ p j = 1 - p i)
    (h : ∀ i j, i ≠ j → m ≤ p i * a i + (1 - p i) * b j ∧
      m ≤ (1 - p i) * a i + p i * b j) :
    Fintype.card ι * m ≤ ∑ i, (p i * a i + (1 - p i) * b i) := by
  apply average
  intro i j hij
  obtain ⟨ha, ha'⟩ := h i j hij
  obtain ⟨hb, hb'⟩ := h j i (Ne.symm hij)
  apply crossed (hp i) (hq i j) ha ha'
  · rcases hq i j with he | he <;> rw [he] at hb hb' <;> linarith only [hb, hb']
  · rcases hq i j with he | he <;> rw [he] at hb hb' <;> linarith only [hb, hb']
-- END READER cube


private theorem decimal : exp (147 / 100) < 87 / 20 := by
  have hb := Real.exp_bound (x := 147 / 200) (by norm_num) (n := 7) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have h : exp (147 / 200) ≤ 20856 / 10000 := by linarith [(abs_le.mp hb).2]
  rw [show (147 / 100 : ℝ) = 147 / 200 + 147 / 200 by norm_num, exp_add, ← sq]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le h 2) (by norm_num)

/-- For the sixth power use the midpoint of the two admissible inward changes. -/
-- BEGIN READER sixth
theorem sixth :
    9 * (∫ t : ℝ in 0..(3 - √6), exp (3 * t - t ^ 2 / 2)) < 12 := by
  set a : ℝ := 3 - √6
  have h₁ : 0 ≤ a := sub_nonneg.mpr (by rw [Real.sqrt_le_iff]; norm_num)
  have h₂ : 8 / 3 * a ≤ 147 / 100 := by
    unfold a
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num), Real.sqrt_nonneg 6]
  let F (t : ℝ) := exp (3 * t - t ^ 2 / 2)
  let G (t : ℝ) := 18 / 17 * exp (8 / 3 * t)
  have hi : IntervalIntegrable G volume 0 a :=
    Continuous.intervalIntegrable (by unfold G; fun_prop) 0 a
  have hf (t : ℝ) :
      HasDerivAt (fun y => 18 / 17 * (3 / 8) * exp (8 / 3 * y)) (G t) t := by
    convert (((hasDerivAt_id' t).const_mul (8 / 3)).exp).const_mul (18 / 17 * (3 / 8))
      using 1
    all_goals first | rfl | (unfold G; ring)
  have hb : (∫ t : ℝ in 0..a, F t) ≤ ∫ t : ℝ in 0..a, G t := by
    apply intervalIntegral.integral_mono_on h₁
      (Continuous.intervalIntegrable (by unfold F; fun_prop) 0 a) hi
    intro t _
    have h : exp (1 / 18) ≤ 18 / 17 := by
      have he := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg (1 / 18))
        (exp_pos (1 / 18)).le
      rw [← exp_add, neg_add_cancel, exp_zero] at he
      linarith only [he]
    unfold F G
    apply le_trans _ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    nlinarith only [sq_nonneg (t - 1 / 3)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) hi,
    mul_zero, exp_zero] at hb
  change 9 * (∫ t in 0..a, F t) < 12
  linarith only [hb, (exp_le_exp.mpr h₂).trans_lt decimal]
-- END READER sixth

end RicciFlow.Bamler.PairRate
