import IndexTheory.Donaldson.GaussianThetaBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Gaussian convergence in finite integral coordinates

The diagonal Gaussian majorant is summable by induction on the number of
integer coordinates.  A coercive lower bound then gives convergence for
nondiagonal quadratic exponents; no false product factorization of those
exponents is used.
-/

namespace IndexTheory.Donaldson
open Complex
open scoped BigOperators

/-- One-dimensional real Gaussian convergence, extracted from mathlib's
two-variable theta-series estimate. -/
theorem summable_int_gaussian {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hs := summable_pow_mul_jacobiTheta₂_term_bound 0
    (div_pos ha Real.pi_pos) 0
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero] at hs
  convert hs using 1
  ext n
  congr 1
  field_simp

/-- The Gaussian of the coordinate square sum is summable in every finite
rank, including rank zero. -/
theorem summable_coordinate_gaussian (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun v : Fin n → ℤ => Real.exp (-a * ∑ i, (v i : ℝ) ^ 2)) := by
  induction n with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ n ih =>
      have hs := (summable_int_gaussian ha).mul_of_nonneg ih
        (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff]
      convert hs using 1
      ext v
      simp only [Function.comp_apply, Fin.consEquiv, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, mul_add, neg_mul, Real.exp_add]

/-- A Gaussian series is summable whenever its exponent has a quadratic
coordinate lower bound, allowing an arbitrary constant error. -/
theorem summable_gaussian_of_coordinate_lower_bound {n : ℕ}
    {weight : (Fin n → ℤ) → ℝ} {δ C y : ℝ} (hδ : 0 < δ) (hy : 0 < y)
    (hcoercive : ∀ v, δ * (∑ i, (v i : ℝ) ^ 2) - C ≤ weight v) :
    Summable (fun v => Real.exp (-Real.pi * weight v * y)) := by
  have hs := (summable_coordinate_gaussian n (mul_pos (mul_pos Real.pi_pos hδ) hy)).mul_left
    (Real.exp (Real.pi * C * y))
  apply hs.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro v
  rw [← Real.exp_add, Real.exp_le_exp]
  have hh := mul_le_mul_of_nonneg_right (hcoercive v) (mul_pos Real.pi_pos hy).le
  nlinarith

section IntegralCoordinates

universe u
variable {V : Type u} [AddCommGroup V] [Module ℤ V]

/-- Coordinate coercivity gives Gaussian summability on the original integral
module, using an actual integral linear equivalence. -/
theorem summable_gaussian_of_integral_coordinates {n : ℕ}
    (e : V ≃ₗ[ℤ] (Fin n → ℤ)) {weight : V → ℝ} {δ C y : ℝ}
    (hδ : 0 < δ) (hy : 0 < y)
    (hcoercive : ∀ v, δ * (∑ i, (e v i : ℝ) ^ 2) - C ≤ weight v) :
    Summable (fun v => Real.exp (-Real.pi * weight v * y)) := by
  rw [← e.toEquiv.symm.summable_iff]
  apply summable_gaussian_of_coordinate_lower_bound hδ hy
  intro v
  change δ * (∑ i, (v i : ℝ) ^ 2) - C ≤ weight (e.symm v)
  simpa only [LinearEquiv.apply_symm_apply] using hcoercive (e.symm v)

/-- Shadow convergence is a subseries of the ordinary quadratic Gaussian at
one quarter the height.  This avoids a second affine coercivity argument. -/
theorem summable_integralShadow_of_summable [IsAddTorsionFree V]
    (B : LinearMap.BilinForm ℤ V) (c : V) {y : ℝ}
    (hs : Summable (fun v => Real.exp (-Real.pi * (B v v : ℝ) * (y / 4)))) :
    Summable (fun v => Real.exp (-Real.pi * integralShadowExponent B c v * y)) := by
  have hi : Function.Injective (fun v : V => (2 : ℤ) • v + c) := by
    intro v w h
    exact (zsmul_right_injective (by norm_num : (2 : ℤ) ≠ 0)) (add_right_cancel h)
  convert hs.comp_injective hi using 1
  ext v
  simp only [Function.comp_apply, integralShadowExponent]
  congr 1
  ring

end IntegralCoordinates

end IndexTheory.Donaldson
