import IndexTheory.Donaldson.GaussianThetaBounds
import IndexTheory.Donaldson.ThetaSupport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Extracting a norm-one vector from equality of actual theta series

Only a first-coefficient inequality is needed for the existing lattice
induction. This avoids formal power-series coefficient uniqueness and counting
all norm-one vectors. Analytic theta equality remains a separate input.
-/

namespace IndexTheory.Donaldson

open Complex Filter
open scoped Topology

universe u

noncomputable def integralTheta {V : Type u} [AddCommGroup V] [Module ℤ V]
    (B : LinearMap.BilinForm ℤ V) (τ : ℂ) : ℂ :=
  gaussianTheta (fun v => (B v v : ℝ)) τ

theorem gaussianTheta_pure_imaginary {ι : Type*} (weight : ι → ℝ) (y : ℝ) :
    gaussianTheta weight (I * (y : ℂ)) =
      ((∑' v, Real.exp (-Real.pi * weight v * y) : ℝ) : ℂ) := by
  rw [gaussianTheta, Complex.ofReal_tsum]
  apply tsum_congr
  intro v
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  calc
    (Real.pi : ℂ) * I * (weight v : ℂ) * (I * (y : ℂ)) =
        (Real.pi : ℂ) * (weight v : ℂ) * (y : ℂ) * I ^ 2 := by ring
    _ = _ := by rw [I_sq]; ring

theorem jacobiTheta_pure_imaginary (y : ℝ) (hy : 0 < y) :
    jacobiTheta (I * (y : ℂ)) =
      ((1 + 2 * ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y) : ℝ) : ℂ) := by
  rw [jacobiTheta_eq_tsum_nat (by simpa using hy)]
  push_cast
  congr 2
  apply tsum_congr
  intro n
  congr 1
  calc
    (Real.pi : ℂ) * I * ((n : ℂ) + 1) ^ 2 * (I * (y : ℂ)) =
        (Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (y : ℂ) * I ^ 2 := by ring
    _ = _ := by rw [I_sq]; ring

theorem real_nat_gaussian_summable (y : ℝ) (hy : 0 < y) :
    Summable (fun n : ℕ => Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * y)) := by
  have hs := (hasSum_nat_jacobiTheta (τ := I * (y : ℂ)) (by simpa using hy)).summable.norm
  convert hs using 1
  ext n
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, pow_two]

theorem jacobiTheta_pure_imaginary_lower (y : ℝ) (hy : 0 < y) :
    1 + 2 * Real.exp (-Real.pi * y) ≤ (jacobiTheta (I * (y : ℂ))).re := by
  rw [jacobiTheta_pure_imaginary y hy, Complex.ofReal_re]
  have hs := real_nat_gaussian_summable y hy
  have h := hs.le_tsum 0 (fun n _ => (Real.exp_pos _).le)
  norm_num only [Nat.cast_zero, zero_add, one_pow, mul_one] at h
  linarith

theorem standardTheta_pure_imaginary_lower (n : ℕ) (hn : 0 < n)
    (y : ℝ) (hy : 0 < y) :
    2 * Real.exp (-Real.pi * y) ≤ ‖standardTheta n (I * (y : ℂ)) - 1‖ := by
  let r : ℝ := 1 + 2 * ∑' m : ℕ, Real.exp (-Real.pi * ((m : ℝ) + 1) ^ 2 * y)
  have hr : jacobiTheta (I * (y : ℂ)) = (r : ℂ) := jacobiTheta_pure_imaginary y hy
  have hlo : 1 + 2 * Real.exp (-Real.pi * y) ≤ r := by
    simpa only [hr, Complex.ofReal_re] using jacobiTheta_pure_imaginary_lower y hy
  have hr1 : 1 ≤ r := by linarith [Real.exp_pos (-Real.pi * y)]
  have hpow : r ≤ r ^ n := le_self_pow₀ hr1 hn.ne'
  rw [standardTheta, hr, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r ^ n - 1)]
  linarith

section Lattice

variable {V : Type u} [AddCommGroup V] [Module ℤ V]

theorem integralTheta_eq_one_add_nonzero (B : LinearMap.BilinForm ℤ V) {τ : ℂ}
    (hs : Summable (fun v : V => exp (Real.pi * I * ((B v v : ℝ) : ℂ) * τ))) :
    integralTheta B τ = 1 + gaussianTheta (fun v : {v : V // v ≠ 0} => (B v v : ℝ)) τ := by
  classical
  have h := hs.sum_add_tsum_compl (s := {0})
  have hset : ((↑({0} : Finset V) : Set V)ᶜ) = {v : V | v ≠ 0} := by ext v; simp
  rw [hset] at h
  simp only [Finset.sum_singleton, map_zero, Int.cast_zero,
    Complex.ofReal_zero, mul_zero, zero_mul, exp_zero] at h
  convert h.symm using 1 <;> rfl

theorem integralTheta_sub_one_bound_of_no_unit
    (B : LinearMap.BilinForm ℤ V) (hpos : PositiveDefinite B)
    (hunit : ∀ v, B v v ≠ 1) {y₀ : ℝ}
    (hs : Summable (fun v : V => Real.exp (-Real.pi * (B v v : ℝ) * y₀)))
    {τ : ℂ} (hy : y₀ ≤ τ.im) :
    ‖integralTheta B τ - 1‖ ≤ Real.exp (-Real.pi * 2 * (τ.im - y₀)) *
      ∑' v : {v : V // v ≠ 0}, Real.exp (-Real.pi * (B v v : ℝ) * y₀) := by
  have hnonneg : ∀ v : V, (0 : ℝ) ≤ (B v v : ℝ) := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact_mod_cast (hpos v hv).le
  rw [integralTheta_eq_one_add_nonzero B (summable_gaussianTheta_of_le hnonneg hs hy),
    add_sub_cancel_left]
  apply norm_gaussianTheta_le (a := 2) _ (hs.subtype (· ≠ 0)) hy
  intro v
  have hv := hpos v v.property
  have hn := hunit v
  have htwo : (2 : ℤ) ≤ B v v := by omega
  exact_mod_cast htwo

/-- Equality with the standard theta series produces an actual unit vector.
The proof uses an exponentially smaller tail if all nonzero norms are ≥2,
and the two explicit ±1 terms in the one-dimensional standard theta series.
It needs no exact count of all unit vectors and no formal q-expansion API. -/
theorem exists_unit_of_integralTheta_eq_standard
    (B : LinearMap.BilinForm ℤ V) (hpos : PositiveDefinite B)
    (n : ℕ) (hn : 0 < n) {y₀ : ℝ}
    (hs : Summable (fun v : V => Real.exp (-Real.pi * (B v v : ℝ) * y₀)))
    (heq : ∀ y : ℝ, 0 < y → integralTheta B (I * (y : ℂ)) =
      standardTheta n (I * (y : ℂ))) : ∃ v, B v v = 1 := by
  classical
  by_contra hunit
  push Not at hunit
  let C : ℝ := ∑' v : {v : V // v ≠ 0}, Real.exp (-Real.pi * (B v v : ℝ) * y₀)
  have hlim : Tendsto (fun y : ℝ => (C * Real.exp (Real.pi * 2 * y₀)) *
      Real.exp (-Real.pi * y)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using h.const_mul (C * Real.exp (Real.pi * 2 * y₀))
  obtain ⟨y, hy, hypos, hsmall⟩ :=
    ((eventually_ge_atTop y₀).and ((eventually_gt_atTop 0).and
      (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 2)))).exists
  have hb := integralTheta_sub_one_bound_of_no_unit B hpos hunit hs
    (τ := I * (y : ℂ)) (by simpa using hy)
  rw [heq y hypos] at hb
  have hlo := standardTheta_pure_imaginary_lower n hn y hypos
  have hbound : 2 * Real.exp (-Real.pi * y) ≤ Real.exp (-Real.pi * 2 * (y - y₀)) * C := by
    simpa only [Complex.I_mul_im, Complex.ofReal_re] using hlo.trans hb
  have hexp : Real.exp (-Real.pi * 2 * (y - y₀)) * C =
      ((C * Real.exp (Real.pi * 2 * y₀)) * Real.exp (-Real.pi * y)) *
        Real.exp (-Real.pi * y) := by
    rw [show -Real.pi * 2 * (y - y₀) =
      Real.pi * 2 * y₀ + (-Real.pi * y + -Real.pi * y) by ring,
      Real.exp_add, Real.exp_add]
    ring
  rw [hexp] at hbound
  nlinarith [Real.exp_pos (-Real.pi * y)]

end Lattice

end IndexTheory.Donaldson
