/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.Dini

/-!
# Uniform dyadic implicit-Euler approximation of the exponential

The coefficients `(1 + x / 2^n)^(-2^n)` converge uniformly to `exp (-x)` on the
entire nonnegative half-line. Monotonicity under doubling gives compact uniform
convergence by Dini's theorem; the uniform bound `(1 + x)⁻¹` controls the tail.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Real

/-- The scalar multiplier for `2^n` implicit Euler steps over unit time. -/
def dyadicEulerCoeff (n : ℕ) (x : ℝ) : ℝ := (1 + x / (2 : ℝ) ^ n)⁻¹ ^ (2 ^ n)

/-- Dyadic Euler coefficients are nonnegative on the nonnegative half-line. -/
theorem dyadicEulerCoeff_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ dyadicEulerCoeff n x := by unfold dyadicEulerCoeff; positivity

private theorem dyadicEulerCoeff_antitone {x : ℝ} (hx : 0 ≤ x) :
    Antitone (fun n => dyadicEulerCoeff n x) := by
  apply antitone_nat_of_succ_le
  intro n
  have hm : 0 < (2 : ℝ) ^ n := by positivity
  have hstep : 1 + x / (2 : ℝ) ^ n ≤ (1 + x / ((2 : ℝ) ^ n * 2)) ^ 2 := by
    have heq : (1 + x / ((2 : ℝ) ^ n * 2)) ^ 2 - (1 + x / (2 : ℝ) ^ n) =
        (x / ((2 : ℝ) ^ n * 2)) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg (x / ((2 : ℝ) ^ n * 2))]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + x / (2 : ℝ) ^ n) hstep (2 ^ n)
  have hpos : 0 < (1 + x / (2 : ℝ) ^ n) ^ (2 ^ n) := by positivity
  have hinv := inv_anti₀ hpos hpow
  simpa only [dyadicEulerCoeff, inv_pow, ← pow_mul,
    pow_succ (2 : ℝ) n, pow_succ (2 : ℕ) n, Nat.mul_comm 2]
    using hinv

private theorem dyadicEulerCoeff_tendsto (x : ℝ) :
    Tendsto (fun n => dyadicEulerCoeff n x) atTop (𝓝 (Real.exp (-x))) := by
  have hpow := (Real.tendsto_one_add_div_pow_exp x).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ)))
  have hinv := hpow.inv₀ (Real.exp_ne_zero x)
  simpa only [dyadicEulerCoeff, Function.comp_apply, inv_pow, Nat.cast_pow,
    Nat.cast_ofNat, ← Real.exp_neg]
    using hinv

/-- A uniform tail bound for all dyadic Euler coefficients. -/
theorem dyadicEulerCoeff_le_inv_one_add (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    dyadicEulerCoeff n x ≤ (1 + x)⁻¹ := by
  have hm : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpow := one_add_mul_le_pow
    (by linarith [div_nonneg hx (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)] :
      -(2 : ℝ) ≤ x / (2 : ℝ) ^ n) (2 ^ n)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hpow
  have hsimp : (2 : ℝ) ^ n * (x / (2 : ℝ) ^ n) = x := by field_simp
  rw [hsimp] at hpow
  simpa only [dyadicEulerCoeff, inv_pow] using inv_anti₀ (by positivity : 0 < 1 + x) hpow

private theorem dyadicEulerCoeff_uniform_Icc (R : ℝ) :
    TendstoUniformlyOn dyadicEulerCoeff (fun x => Real.exp (-x)) atTop (Icc 0 R) := by
  apply Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
  · intro n x hx
    have hx0 : 0 ≤ x := hx.1
    unfold dyadicEulerCoeff
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro x hx
    exact dyadicEulerCoeff_antitone hx.1
  · fun_prop
  · intro x _
    exact dyadicEulerCoeff_tendsto x

/-- Dyadic implicit-Euler coefficients converge uniformly on the nonnegative half-line. -/
theorem tendstoUniformlyOn_dyadicEulerCoeff :
    TendstoUniformlyOn dyadicEulerCoeff (fun x => Real.exp (-x)) atTop (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let R : ℝ := ε⁻¹
  have hR : 0 < R := inv_pos.mpr hε
  have hsmall : (1 + R)⁻¹ < ε := by
    apply (inv_lt_iff_one_lt_mul₀ (by positivity : 0 < 1 + R)).mpr
    dsimp only [R]
    nlinarith [mul_inv_cancel₀ hε.ne']
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (dyadicEulerCoeff_uniform_Icc R)) ε hε]
    with n hn
  intro x hx
  by_cases hxr : x ≤ R
  · exact hn x ⟨hx, hxr⟩
  · have hrx : R ≤ x := (lt_of_not_ge hxr).le
    have htail : (1 + x)⁻¹ < ε :=
      (inv_anti₀ (by positivity : 0 < 1 + R) (by linarith)).trans_lt hsmall
    have he : Real.exp (-x) ≤ (1 + x)⁻¹ :=
      le_of_tendsto (dyadicEulerCoeff_tendsto x)
        (Eventually.of_forall fun j => dyadicEulerCoeff_le_inv_one_add j hx)
    have he_lt := he.trans_lt htail
    have hd_lt := (dyadicEulerCoeff_le_inv_one_add n hx).trans_lt htail
    have hd0 := dyadicEulerCoeff_nonneg n hx
    have he0 := (Real.exp_pos (-x)).le
    rw [Real.dist_eq]
    apply abs_sub_lt_iff.mpr
    constructor <;> linarith
end Real
