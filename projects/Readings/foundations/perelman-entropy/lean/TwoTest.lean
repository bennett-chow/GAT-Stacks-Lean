/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Bamler.MetricFlow.GaussianQuantileCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp Gaussian rate test for a biased pair

Here p weights the loss at the upper quantile. For the reverse orientation
one uses 1 - p. The rate inequality is precisely the scalar inequality
needed at a first contact of the two-function comparison barrier.
We also reduce the finite-cube exponential cost and certify the two
numerical inequalities distinguishing four from five factors.
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Bamler.TwoTest

/-- The positive exponential weight. -/
def weight (p v : ℝ) := p * Real.exp v + (1 - p) * Real.exp (-v)

/-- The average weight along a tilt. -/
def profile (p z : ℝ) := ∫ t : ℝ in 0..1, weight p (z * t)

/-- The sum of the two quantile losses, with the common rate removed. -/
def loss (p x y a : ℝ) :=
  p * ((gaussianProfile x - gaussianProfile (x - a)) / gaussianDensity x) +
  (1 - p) * ((gaussianProfile (y + a) - gaussianProfile y) / gaussianDensity y)

/-- Rate required for a gap h and unused part h - a. -/
def demand (h a : ℝ) :=
  (a * (2 * h - a) + (a * (2 * h - a)) ^ 2 / 24) / h

/-- The scalar test includes every positive gap and every positive
amount of that gap left after deducting the fixed separation. -/
def RateLaw (p α : ℝ) : Prop :=
  ∀ x y a : ℝ, 0 < a → a ≤ x - y → demand (x - y) a ≤ α * loss p x y a

-- BEGIN READER profile_zero
theorem profile_zero (p : ℝ) : profile p 0 = 1 := by
  simp [profile, weight, intervalIntegral.integral_const]
-- END READER profile_zero

-- BEGIN READER profile_flip
theorem profile_flip (p z : ℝ) : profile (1 - p) z = profile p (-z) := by
  unfold profile
  apply intervalIntegral.integral_congr
  intro t _
  simp only [weight, neg_mul, neg_neg, sub_sub_cancel]
  ring
-- END READER profile_flip

private theorem weight_aux (p a b : ℝ) (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (ha : 0 < a) (hb : 0 < b) (hab : a * b = 1) :
    2 / 3 ≤ p * a + (1 - p) * b := by
  have hl : 2 / 3 ≤ 1 / 4 * a + (1 - 1 / 4) * b := by
    apply le_of_mul_le_mul_right _ ha
    nlinarith [sq_nonneg (a - 4 / 3)]
  have hu : 2 / 3 ≤ 3 / 4 * a + (1 - 3 / 4) * b := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith [sq_nonneg (b - 4 / 3)]
  rcases le_total a b with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr h)]

-- BEGIN READER weight_lower
theorem weight_lower {p : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) (v : ℝ) :
    2 / 3 ≤ weight p v := by
  apply weight_aux p _ _ hp (Real.exp_pos _) (Real.exp_pos _)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
-- END READER weight_lower

private theorem density_ratio (x y : ℝ) :
    gaussianDensity y / gaussianDensity x = Real.exp ((x ^ 2 - y ^ 2) / 4) := by
  rw [gaussianDensity, gaussianDensity,
    show (x ^ 2 - y ^ 2) / 4 = -(y ^ 2) / 4 - -(x ^ 2) / 4 by ring, Real.exp_sub]
  have hp : 0 < Real.sqrt (4 * Real.pi) := by positivity
  field_simp

/-- Separate the gap from the common translation of the two levels. -/
def integrand (p h a z t : ℝ) :=
  weight p (z * t) * Real.exp (a * t * (h - a * t) / 4)

private theorem integrable (p h a z : ℝ) :
    IntervalIntegrable (integrand p h a z) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold integrand weight
  fun_prop

private theorem loss_deriv (p x y a t : ℝ) :
    HasDerivAt (fun u => loss p x y (a * u))
      (a * integrand p (x - y) a ((x + y) * a / 4) t) t := by
  have ht := (hasDerivAt_id' t).const_mul a
  have hu := ((hasDerivAt_gaussianProfile_density _).comp t (ht.const_sub x))
  have hv := ((hasDerivAt_gaussianProfile_density _).comp t (ht.const_add y))
  have hd := (((hu.const_sub (gaussianProfile x)).div_const (gaussianDensity x)).const_mul p).add
    (((hv.sub_const (gaussianProfile y)).div_const (gaussianDensity y)).const_mul (1 - p))
  unfold loss
  convert hd using 1
  · rfl
  simp only [integrand, weight]
  have eq₁ := density_ratio x (x - a * t)
  have eq₂ := density_ratio y (y + a * t)
  rw [show (x ^ 2 - (x - a * t) ^ 2) / 4 =
      (x + y) * a / 4 * t + a * t * (x - y - a * t) / 4 by ring, Real.exp_add] at eq₁
  rw [show (y ^ 2 - (y + a * t) ^ 2) / 4 =
      -((x + y) * a / 4 * t) + a * t * (x - y - a * t) / 4 by ring, Real.exp_add] at eq₂
  rw [add_mul, mul_assoc p, mul_assoc (1 - p), ← eq₁, ← eq₂]
  ring

-- BEGIN READER loss_integral
theorem loss_integral (p x y a : ℝ) :
    loss p x y a =
      a * ∫ t : ℝ in 0..1, integrand p (x - y) a ((x + y) * a / 4) t := by
  rw [← intervalIntegral.integral_const_mul]
  have hi := (integrable p (x - y) a ((x + y) * a / 4)).const_mul a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => loss_deriv p x y a t) hi]
  simp [loss]
-- END READER loss_integral


private theorem weight_integrable (p z : ℝ) :
    IntervalIntegrable (fun t => weight p (z * t)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold weight
  fun_prop

private theorem extra (h a : ℝ) :
    (∫ t : ℝ in 0..1, a * t * (h - a * t) / 3) = a * h / 6 - a ^ 2 / 9 := by
  have hd (t : ℝ) :
      HasDerivAt (fun u => a * h * u ^ 2 / 6 - a ^ 2 * u ^ 3 / 9)
        (a * t * (h - a * t) / 3) t := by
    convert (((hasDerivAt_pow 2 t).const_mul (a * h)).div_const 6).sub
      (((hasDerivAt_pow 3 t).const_mul (a ^ 2)).div_const 9) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

-- BEGIN READER integrated_lower
theorem integrated_lower {p α h a : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hα : 2 ≤ α) (ha : 0 < a) (hah : a ≤ h) (z : ℝ) :
    α * profile p z + (a * h / 6 - a ^ 2 / 9) ≤
      α * ∫ t : ℝ in 0..1, integrand p h a z t := by
  have hi : IntervalIntegrable (fun t => a * t * (h - a * t) / 3) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold profile
  rw [← extra, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((weight_integrable p z).const_mul α) hi,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (((weight_integrable p z).const_mul α).add hi) ((integrable p h a z).const_mul α)
  intro t ht
  have ht' := mul_nonneg (mul_nonneg ha.le ht.1)
    (sub_nonneg.mpr ((mul_le_of_le_one_right ha.le ht.2).trans hah))
  have hw : 4 / 3 ≤ α * weight p (z * t) :=
    calc
      _ = 2 * (2 / 3 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul hα (weight_lower hp _) (by norm_num) (by linarith)
  set v := a * t * (h - a * t)
  have hw' := mul_le_mul_of_nonneg_right hw ht'
  have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v / 4))
    (show 0 ≤ α * weight p (z * t) by linarith)
  simp only [integrand]
  linarith
-- END READER integrated_lower

-- BEGIN READER barrier_slack
theorem barrier_slack {h a : ℝ} (ha : 0 < a) (hah : a ≤ h) :
    demand h a + a ^ 2 / h + a ^ 3 / 72 ≤ a * (2 + (a * h / 6 - a ^ 2 / 9)) := by
  have hh := ha.trans_le hah
  unfold demand
  field_simp
  nlinarith only [mul_nonneg (pow_nonneg ha.le 2) (sub_nonneg.mpr hah)]
-- END READER barrier_slack

-- BEGIN READER rate_margin
theorem rate_margin {p α x y a : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hc : ∀ z, 2 ≤ α * profile p z) (ha : 0 < a) (hah : a ≤ x - y) :
    demand (x - y) a + a ^ 2 / (x - y) + a ^ 3 / 72 ≤ α * loss p x y a := by
  have hα := hc 0
  rw [profile_zero, mul_one] at hα
  rw [loss_integral, mul_left_comm α a]
  apply (barrier_slack ha hah).trans
  exact mul_le_mul_of_nonneg_left
    ((add_le_add_left (hc _) _).trans (integrated_lower hp hα ha hah _)) ha.le
-- END READER rate_margin

private theorem integral_upper {p a : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (ha : 0 < a) (z : ℝ) :
    (∫ t : ℝ in 0..1, integrand p 1 a z t) ≤ Real.exp (a / 4) * profile p z := by
  unfold profile
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (integrable p 1 a z) ((weight_integrable p z).const_mul _)
  intro t ht
  rw [integrand, mul_comm (weight _ _)]
  apply mul_le_mul_of_nonneg_right _ (by linarith [weight_lower hp (z * t)])
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (a * t), mul_le_of_le_one_right ha.le ht.2]

-- BEGIN READER unit_gap_test
theorem unit_gap_test {p α : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hα : 0 ≤ α) (hr : RateLaw p α) (z : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    2 - a ≤ α * (Real.exp (a / 4) * profile p z) := by
  let x := 2 * z / a + 1 / 2
  let y := 2 * z / a - 1 / 2
  have hxy : x - y = 1 := by dsimp [x, y]; ring
  have hz : (x + y) * a / 4 = z := by
    dsimp [x, y]
    field_simp
    ring
  have ht := hr x y a ha (hxy.symm ▸ ha')
  rw [loss_integral, hxy, hz, mul_left_comm α a] at ht
  apply le_of_mul_le_mul_left _ ha
  have hb : a * (2 - a) ≤ demand 1 a := by
    unfold demand
    nlinarith [sq_nonneg (a * (2 - a))]
  exact (hb.trans ht).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (integral_upper hp ha z) hα) ha.le)
-- END READER unit_gap_test

-- BEGIN READER necessary
theorem necessary {p α : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hα : 0 ≤ α) (hr : RateLaw p α) (z : ℝ) : 2 ≤ α * profile p z := by
  have hu : Tendsto (fun a : ℝ => 2 - a) (𝓝[>] (0 : ℝ)) (𝓝 (2 - 0)) :=
    (show Continuous (fun a : ℝ => 2 - a) by fun_prop).continuousWithinAt
  have hv : Tendsto (fun a : ℝ => α * (Real.exp (a / 4) * profile p z))
      (𝓝[>] (0 : ℝ)) (𝓝 (α * (Real.exp (0 / 4) * profile p z))) :=
    (show Continuous (fun a : ℝ => α * (Real.exp (a / 4) * profile p z))
      by fun_prop).continuousWithinAt
  have ht := le_of_tendsto_of_tendsto hu hv (by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with a ha ha'
    exact unit_gap_test hp hα hr z ha (le_of_lt ha'))
  simpa using ht
-- END READER necessary

-- BEGIN READER rate_iff
theorem rate_iff {p α : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) (hα : 0 ≤ α) :
    RateLaw p α ↔ ∀ z, 2 ≤ α * profile p z := by
  refine ⟨necessary hp hα, ?_⟩
  intro hc x y a ha hah
  apply le_trans _ (rate_margin hp hc ha hah)
  have hh := ha.trans_le hah
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
-- END READER rate_iff

-- BEGIN READER profile_formula
theorem profile_formula (p z : ℝ) :
    z * profile p z =
      p * (Real.exp z - 1) + (1 - p) * (1 - Real.exp (-z)) := by
  have hd (t : ℝ) :
      HasDerivAt (fun u => p * Real.exp (z * u) - (1 - p) * Real.exp (-(z * u)))
        (z * weight p (z * t)) t := by
    have hv := (hasDerivAt_id' t).const_mul z
    convert (hv.exp.const_mul p).sub (hv.neg.exp.const_mul (1 - p)) using 1
    simp only [weight, Pi.neg_apply]
    ring
  unfold profile
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((weight_integrable p z).const_mul z)]
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
  ring
-- END READER profile_formula

private theorem affine (s z c : ℝ) :
    (∫ t : ℝ in 0..1, 1 + s * (z * t) + c) = 1 + s * z / 2 + c := by
  have hd (t : ℝ) :
      HasDerivAt (fun u => u + s * z * u ^ 2 / 2 + c * u) (1 + s * (z * t) + c) t := by
    convert ((hasDerivAt_id' t).add
      (((hasDerivAt_pow 2 t).const_mul (s * z)).div_const 2)).add
        ((hasDerivAt_id' t).const_mul c) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private theorem exp_bound {v : ℝ} (hv : v ≤ 1 / 2) :
    Real.exp v ≤ 1 + v + 2 * v ^ 2 := by
  apply le_of_mul_le_mul_right _ (show 0 < 1 - v by linarith)
  calc
    _ ≤ Real.exp v * Real.exp (-v) := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-v)]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv)]

-- BEGIN READER profile_tilt
theorem profile_tilt {p : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    profile p ((1 - 2 * p) / 8) ≤ 1 - (2 * p - 1) ^ 2 / 32 := by
  let z := (1 - 2 * p) / 8
  have hz : |z| ≤ 1 / 2 := by
    dsimp [z]
    exact abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [show 1 - (2 * p - 1) ^ 2 / 32 = 1 + (2 * p - 1) * z / 2 + 2 * z ^ 2 by
    dsimp [z]
    ring, ← affine]
  unfold profile
  apply intervalIntegral.integral_mono_on (by norm_num) (weight_integrable p z)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  have hb : |z * t| ≤ |z| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  have hsq : (z * t) ^ 2 ≤ z ^ 2 := sq_le_sq.mpr hb
  obtain ⟨hn, hpos⟩ := abs_le.mp (hb.trans hz)
  have h₁ : Real.exp (z * t) ≤ 1 + z * t + 2 * z ^ 2 := by
    linarith [exp_bound hpos]
  have h₂ : Real.exp (-(z * t)) ≤ 1 - z * t + 2 * z ^ 2 := by
    linarith [exp_bound (show -(z * t) ≤ 1 / 2 by linarith)]
  unfold weight
  change p * Real.exp (z * t) + (1 - p) * Real.exp (-(z * t)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ p by linarith [hp.1]),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1 - p by linarith [hp.2])]
-- END READER profile_tilt

-- BEGIN READER critical_rate_iff
theorem critical_rate_iff {p : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    RateLaw p 2 ↔ p = 1 / 2 := by
  rw [rate_iff hp (by norm_num)]
  constructor
  · intro h
    by_contra hn
    have hn' : 2 * p - 1 ≠ 0 := by intro h'; apply hn; linarith
    nlinarith [h ((1 - 2 * p) / 8), profile_tilt hp, sq_pos_of_ne_zero hn']
  · rintro rfl z
    have hl : 1 ≤ profile (1 / 2) z := by
      have hint : (∫ _ : ℝ in 0..1, (1 : ℝ)) = 1 := by simp
      calc
        _ = ∫ _ : ℝ in 0..1, (1 : ℝ) := hint.symm
        _ ≤ _ := by
          unfold profile
          apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (weight_integrable (1 / 2) z)
          intro t _
          unfold weight
          linarith [Real.add_one_le_exp (z * t), Real.add_one_le_exp (-(z * t))]
    linarith
-- END READER critical_rate_iff

/-! ## Reducing the finite cube to two neighboring increments -/

/-- The exponential loss, multiplied by the positive tilt. -/
def cost (p A B z : ℝ) :=
  p * (1 - Real.exp (-(z * A))) + (1 - p) * (Real.exp (z * B) - 1)

/-- The same expression after writing s = exp(z(c-A)) and r = exp(zB). -/
def linearCost (p H s r : ℝ) := 2 * p - 1 - p * H * s + (1 - p) * r

/-- A common slope for both possible orientations. -/
def slope (q H : ℝ) := (q * H + 1 - q) / 2

-- BEGIN READER off_diagonal
theorem off_diagonal {ι : Type*} [Fintype ι] [Nontrivial ι] (s r : ι → ℝ)
    (h : ∀ i j, i ≠ j → s i ≤ r j) :
    ∑ i, s i ≤ ∑ i, r i := by
  classical
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  have hi (i : ι) : Fintype.card ι * s i ≤ (∑ j, r j) + (s i - r i) := by
    calc
      _ = ∑ _j : ι, s i := by simp
      _ ≤ ∑ j : ι, (r j + if j = i then s i - r i else 0) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases he : j = i
        · simp [he]
        · simpa [he] using h i j (Ne.symm he)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
  linarith only [hs]
-- END READER off_diagonal

-- BEGIN READER affine_bound
theorem affine_bound {q H p l u s r b : ℝ} (hq : q ∈ Icc (1 / 2 : ℝ) 1)
    (hH : H ∈ Icc (0 : ℝ) 1) (hp : p = q ∨ p = 1 - q)
    (hs : s ∈ Icc l u) (hr : r ∈ Icc l u)
    (hl : b ≤ linearCost p H l l) (hu : b ≤ linearCost p H u u) :
    b + slope q H * (r - s) ≤ linearCost p H s r := by
  unfold slope linearCost at *
  rcases hp with rfl | rfl
  · rcases le_total 0 (1 - p - p * H) with hd | hd
    · linarith only [hl, mul_nonneg hd (sub_nonneg.mpr hs.1),
        mul_nonneg hd (sub_nonneg.mpr hr.1)]
    · linarith only [hu, mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hs.2),
        mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hr.2)]
  · have ht : 0 ≤ (q * H + 1 - q) / 2 - (1 - q) * H := by
      linarith only [mul_nonneg (show 0 ≤ 2 * q - 1 by linarith [hq.1]) hH.1,
        mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hH.2)]
    have hv : 0 ≤ q - (q * H + 1 - q) / 2 := by
      linarith [hq.1, mul_nonneg (show 0 ≤ q by linarith [hq.1]) (sub_nonneg.mpr hH.2)]
    linarith only [hl, mul_nonneg ht (sub_nonneg.mpr hs.1),
      mul_nonneg hv (sub_nonneg.mpr hr.1)]
-- END READER affine_bound

private theorem cost_repr (p u v A B z : ℝ) :
    cost p A B z = linearCost p (Real.exp (-(z * (u + v))))
      (Real.exp (z * (u + v - A))) (Real.exp (z * B)) := by
  unfold linearCost cost
  rw [mul_assoc p, ← Real.exp_add, show -(z * (u + v)) + z * (u + v - A) = -(z * A) by ring]
  ring

private theorem monotone_cost {p a b A B z : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (ha : a ≤ A) (hb : b ≤ B) (hz : 0 ≤ z) : cost p a b z ≤ cost p A B z := by
  unfold cost
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ha hz))) _) hp.1)
    (mul_le_mul_of_nonneg_left (sub_le_sub
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hz)) (le_refl _)) (sub_nonneg.mpr hp.2))

-- BEGIN READER cube_bound
theorem cube_bound {ι : Type*} [Fintype ι] [Nontrivial ι]
    {q u v z b : ℝ} (p A B : ι → ℝ)
    (hq : q ∈ Icc (1 / 2 : ℝ) 1) (hu : 0 ≤ u) (hv : u ≤ v) (hz : 0 ≤ z)
    (hp : ∀ i, p i = q ∨ p i = 1 - q) (ha : ∀ i, u ≤ A i) (hb : ∀ i, u ≤ B i)
    (hc : ∀ i j, i ≠ j → u + v ≤ A i + B j)
    (h : ∀ w, w = q ∨ w = 1 - q → b ≤ cost w u v z ∧ b ≤ cost w v u z) :
    Fintype.card ι * b ≤ ∑ i, cost (p i) (A i) (B i) z := by
  let s (i : ι) := Real.exp (z * (u + v - min v (A i)))
  let r (j : ι) := Real.exp (z * min v (B j))
  let H := Real.exp (-(z * (u + v)))
  have hH : H ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hz (by linarith)))⟩
  have hsr : ∑ i, s i ≤ ∑ j, r j := by
    apply off_diagonal
    intro i j hij
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hz
    apply le_min
    · linarith [le_min hv (ha i)]
    · rcases min_choice v (A i) with he | he
      · linarith [hb j]
      · linarith [hc i j hij]
  have he (i : ι) : b + slope q H * (r i - s i) ≤ cost (p i) (A i) (B i) z := by
    have hpi : p i ∈ Icc (0 : ℝ) 1 := by
      rcases hp i with hi | hi <;> constructor <;> linarith [hq.1, hq.2]
    apply le_trans _ (monotone_cost hpi (min_le_right v _) (min_le_right v _) hz)
    rw [cost_repr (p i) u v]
    refine affine_bound hq hH (hp i) (l := Real.exp (z * u)) (u := Real.exp (z * v)) ?_ ?_ ?_ ?_
    · constructor
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [min_le_left v (A i)]) hz)
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [le_min hv (ha i)]) hz)
    · exact ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_min hv (hb i)) hz),
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) hz)⟩
    · have ht := (h _ (hp i)).2
      rw [cost_repr (p i) u v, add_sub_cancel_right] at ht
      exact ht
    · have ht := (h _ (hp i)).1
      rw [cost_repr (p i) u v, add_sub_cancel_left] at ht
      exact ht
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  apply le_trans _ hs
  apply le_add_of_nonneg_right
  exact mul_nonneg (by unfold slope; nlinarith [hq.1, hq.2, hH.1]) (sub_nonneg.mpr hsr)
-- END READER cube_bound


/-! ## Tangent bounds for the first four powers -/

def speed (p A B t : ℝ) :=
  p * A * Real.exp (-(t * A)) + (1 - p) * B * Real.exp (t * B)

/-- Taylor's supporting line, integrated from zero to a variable endpoint. -/
private def remainder (t z x : ℝ) :=
  t ^ 2 * (Real.exp (z * x) - 1) -
    z * ((2 * t - z) * (Real.exp (t * x) - 1) +
      (z - t) * x * t * Real.exp (t * x))

private theorem remainder_mono (t : ℝ) {z : ℝ} (hz : 0 ≤ z) : Monotone (remainder t z) := by
  have hd (x : ℝ) :
      HasDerivAt (remainder t z) (z * t ^ 2 *
        (Real.exp (z * x) - Real.exp (t * x) * (1 + (z - t) * x))) x := by
    have ht := ((hasDerivAt_id' x).const_mul t).exp
    have hg := (((hasDerivAt_id' x).const_mul z).exp.sub_const 1).const_mul (t ^ 2)
    have hh := (ht.sub_const 1).const_mul (2 * t - z)
    have hi := ((((hasDerivAt_id' x).const_mul (z - t)).mul_const t).mul ht)
    unfold remainder
    convert hg.sub ((hh.add hi).const_mul z) using 1
    ring
  apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  rw [show z * x = t * x + (z - t) * x by ring, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [Real.add_one_le_exp ((z - t) * x)]

-- BEGIN READER tangent
theorem tangent {p A B t z : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < t) (hz : 0 ≤ z)
    (hd : cost p A B t ≤ t * speed p A B t)
    (hi : t * (1 / 2 + speed p A B t) ≤ 2 * cost p A B t) :
    z / 2 ≤ cost p A B z := by
  have hr : remainder t z 0 = 0 := by simp [remainder]
  have hu := mul_le_mul_of_nonneg_left (remainder_mono t hz (neg_nonpos.mpr ha)) hp.1
  have hv := mul_le_mul_of_nonneg_left (remainder_mono t hz hb) (sub_nonneg.mpr hp.2)
  rw [hr] at hu hv
  have h₁ := mul_le_mul_of_nonneg_left hd (sq_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_left hi (mul_nonneg hz ht.le)
  apply le_of_mul_le_mul_left _ (show 0 < t ^ 2 by positivity)
  unfold cost speed remainder at *
  simp only [mul_neg] at hu
  linarith only [h₁, h₂, hu, hv]
-- END READER tangent

-- BEGIN READER tangent_zero
theorem tangent_zero {p A B z : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z)
    (hd : p * A ^ 2 ≤ (1 - p) * B ^ 2)
    (hi : 1 / 2 ≤ p * A + (1 - p) * B) :
    z / 2 ≤ cost p A B z := by
  let f (x : ℝ) := Real.exp x - (1 + x + x ^ 2 / 2)
  have hm : Monotone f := by
    have hg (x : ℝ) : HasDerivAt f (Real.exp x - (1 + x)) x := by
      unfold f
      convert (Real.hasDerivAt_exp x).sub (((hasDerivAt_id' x).const_add 1).add
        ((hasDerivAt_pow 2 x).div_const 2)) using 1
      norm_num
    apply monotone_of_deriv_nonneg (fun x => (hg x).differentiableAt)
    intro x
    rw [(hg x).deriv]
    linarith [Real.add_one_le_exp x]
  have he : f 0 = 0 := by simp [f]
  have hu := mul_le_mul_of_nonneg_left (hm (neg_nonpos.mpr (mul_nonneg hz ha))) hp.1
  have hv := mul_le_mul_of_nonneg_left (hm (mul_nonneg hz hb)) (sub_nonneg.mpr hp.2)
  rw [he] at hu hv
  dsimp [f] at hu hv
  unfold cost
  linarith only [hu, hv, mul_le_mul_of_nonneg_left hd (sq_nonneg z),
    mul_le_mul_of_nonneg_left hi hz]
-- END READER tangent_zero


private theorem double_bounds (x l u : ℝ) (hx : |x| ≤ 1)
    (hl : 0 ≤ l)
    (h₁ : l + |x| ^ 7 * (8 / (5040 * 7)) ≤
      ∑ i ∈ Finset.range 7, x ^ i / i.factorial)
    (h₂ : (∑ i ∈ Finset.range 7, x ^ i / i.factorial) +
      |x| ^ 7 * (8 / (5040 * 7)) ≤ u) :
    Real.exp (2 * x) ∈ Icc (l ^ 2) (u ^ 2) := by
  have hb := Real.exp_bound hx (n := 7) (by decide)
  norm_num only [Nat.factorial, Nat.succ_eq_add_one, Nat.cast_ofNat] at hb
  obtain ⟨ha, hc⟩ := abs_le.mp hb
  have he : l ≤ Real.exp x := by linarith
  have hf : Real.exp x ≤ u := by linarith
  rw [two_mul, Real.exp_add, ← sq]
  exact ⟨pow_le_pow_left₀ hl he 2, pow_le_pow_left₀ (Real.exp_pos x).le hf 2⟩


private theorem exp0 :
    Real.exp (-321 / 500) ∈ Icc ((7253 / 10000) ^ 2) ((7256 / 10000) ^ 2) := by
  rw [show (-321 / 500 : ℝ) = 2 * (-321 / 1000) by norm_num]
  apply double_bounds <;> norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem exp1 :
    Real.exp (381 / 500) ∈ Icc ((14636 / 10000) ^ 2) ((14639 / 10000) ^ 2) := by
  rw [show (381 / 500 : ℝ) = 2 * (381 / 1000) by norm_num]
  apply double_bounds <;> norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem exp2 :
    Real.exp (-2413 / 2000) ∈ Icc ((5469 / 10000) ^ 2) ((5472 / 10000) ^ 2) := by
  rw [show (-2413 / 2000 : ℝ) = 2 * (-2413 / 4000) by norm_num]
  apply double_bounds <;> norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem exp3 :
    Real.exp (2033 / 2000) ∈ Icc ((16622 / 10000) ^ 2) ((16625 / 10000) ^ 2) := by
  rw [show (2033 / 2000 : ℝ) = 2 * (2033 / 4000) by norm_num]
  apply double_bounds <;> norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem exp4 :
    Real.exp (-27 / 25) ∈ Icc ((5826 / 10000) ^ 2) ((5829 / 10000) ^ 2) := by
  rw [show (-27 / 25 : ℝ) = 2 * (-27 / 50) by norm_num]
  apply double_bounds <;> norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem exp5 :
    Real.exp (477 / 500) ∈ Icc ((16111 / 10000) ^ 2) ((16114 / 10000) ^ 2) := by
  rw [show (477 / 500 : ℝ) = 2 * (477 / 1000) by norm_num]
  apply double_bounds <;> norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem affine_p {A B z p : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4))
    (hl : z / 2 ≤ cost (1 / 4) A B z) (hu : z / 2 ≤ cost (3 / 4) A B z) :
    z / 2 ≤ cost p A B z := by
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.2)
  have h₂ := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hp.1)
  unfold cost at *
  linarith only [h₁, h₂]

-- BEGIN READER four_tangents
theorem four_tangents {p z : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) (hz : 0 ≤ z) :
    z / 2 ≤ cost p (107 / 200) (127 / 200) z ∧
    z / 2 ≤ cost p (127 / 200) (107 / 200) z := by
  constructor
  · refine affine_p hp (tangent_zero (by norm_num [mem_Icc]) (by norm_num)
      (by norm_num) hz (by norm_num) (by norm_num)) ?_
    apply tangent (t := 6 / 5) (by norm_num [mem_Icc]) (by norm_num)
      (by norm_num) (by norm_num) hz
    all_goals
      norm_num [cost, speed]
      linarith only [exp0.1, exp0.2, exp1.1, exp1.2]
  · refine affine_p hp (tangent_zero (by norm_num [mem_Icc]) (by norm_num)
      (by norm_num) hz (by norm_num) (by norm_num)) ?_
    apply tangent (t := 19 / 10) (by norm_num [mem_Icc]) (by norm_num)
      (by norm_num) (by norm_num) hz
    all_goals
      norm_num [cost, speed]
      linarith only [exp2.1, exp2.2, exp3.1, exp3.2]
-- END READER four_tangents

/-- The edge increment forced by comparing a neighbor with the far corner. -/
def small (n : ℝ) := n - Real.sqrt (n * (n - 1))

/-- The complementary increment when two distinct neighbors are saturated. -/
def large (n : ℝ) := Real.sqrt (n * (n - 1)) - Real.sqrt (n * (n - 2))

-- BEGIN READER fourth_cost
theorem fourth_cost {p z : ℝ} (hp : p ∈ Icc (1 / 4 : ℝ) (3 / 4)) (hz : 0 ≤ z) :
    z / 2 ≤ cost p (small 4) (large 4) z ∧
    z / 2 ≤ cost p (large 4) (small 4) z := by
  have h₁ : 3464 / 1000 ≤ Real.sqrt 12 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num), Real.sqrt_nonneg 12]
  have h₂ : Real.sqrt 12 ≤ 3465 / 1000 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 12 by norm_num)]
  have h₃ : Real.sqrt 8 ≤ 2829 / 1000 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)]
  have hs : 107 / 200 ≤ small 4 := by
    norm_num [small]
    linarith
  have hl : 127 / 200 ≤ large 4 := by
    norm_num [large]
    linarith
  have hpi : p ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [hp.1, hp.2]
  obtain ⟨h, k⟩ := four_tangents hp hz
  exact ⟨h.trans (monotone_cost hpi hs hl hz), k.trans (monotone_cost hpi hl hs hz)⟩
-- END READER fourth_cost

-- BEGIN READER fifth_cost
theorem fifth_cost : cost (3 / 4) (large 5) (small 5) (9 / 5) < (9 / 5) / 2 := by
  have h₁ : 447 / 100 ≤ Real.sqrt 20 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 20 by norm_num), Real.sqrt_nonneg 20]
  have h₂ : Real.sqrt 20 ≤ 44722 / 10000 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 20 by norm_num)]
  have h₃ : 38723 / 10000 ≤ Real.sqrt 15 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num), Real.sqrt_nonneg 15]
  have hs : small 5 ≤ 53 / 100 := by
    norm_num [small]
    linarith
  have hl : large 5 ≤ 3 / 5 := by
    norm_num [large]
    linarith
  apply lt_of_le_of_lt (monotone_cost (by norm_num [mem_Icc]) hl hs (by norm_num))
  norm_num [cost]
  linarith only [exp4.1, exp5.2]
-- END READER fifth_cost

end Bamler.TwoTest
