/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Holder

/-!
# Explicit complex norming functions for the bilinear integral pairing

For an actual Lp function with p>1, conjugate phase and the (p-1)-st power of
its modulus produce an Lq function of norm at most one attaining the Lp norm.
The pairing is bilinear, so the conjugate is part of the fixed norming function.
The zero-norm branch requires neither a nonzero measure nor a norm-one witness.
-/

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace MeasureTheory

private def complexNormingPower (p : ℝ) (z : ℂ) : ℂ :=
  conj z / (‖z‖ : ℂ) * (‖z‖ ^ (p - 1) : ℝ)

private theorem norm_complexNormingPower {p : ℝ} (hp : 1 < p) (z : ℂ) :
    ‖complexNormingPower p z‖ = ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · simp [complexNormingPower, hz, Real.zero_rpow (sub_pos.mpr hp).ne']
  · simp [complexNormingPower,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), norm_ne_zero_iff.mpr hz]

private theorem mul_complexNormingPower {p : ℝ} (hp : 1 < p) (z : ℂ) :
    z * complexNormingPower p z = (‖z‖ ^ p : ℝ) := by
  by_cases hz : z = 0
  · simp [complexNormingPower, hz, Real.zero_rpow (by linarith : p ≠ 0)]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  calc
    z * complexNormingPower p z =
        (z * conj z) / (‖z‖ : ℂ) * (‖z‖ ^ (p - 1) : ℝ) := by
      unfold complexNormingPower
      ring
    _ = ((‖z‖ ^ 2 / ‖z‖ * ‖z‖ ^ (p - 1) : ℝ) : ℂ) := by
      rw [Complex.mul_conj']
      push_cast
      rfl
    _ = (‖z‖ ^ p : ℝ) := by
      congr 1
      rw [Real.rpow_sub_one hn]
      field_simp

/-- An explicit norming function for the COMPLEX BILINEAR integral pairing.
The at-most-one norm includes zero functions and zero measures honestly. -/
theorem MemLp.exists_complex_norming_function
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 < p) {h : α → ℂ} (hh : MemLp h (ENNReal.ofReal p) μ) :
    ∃ g : α → ℂ,
      MemLp g (ENNReal.ofReal (p / (p - 1))) μ ∧
      lpNorm g (ENNReal.ofReal (p / (p - 1))) μ ≤ 1 ∧
      Integrable (fun x => h x * g x) μ ∧
      (∫ x, h x * g x ∂μ) = (lpNorm h (ENNReal.ofReal p) μ : ℂ) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hps : 0 < p - 1 := sub_pos.mpr hp
  let q := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hps
  have hqmul : q * (p - 1) = p := div_mul_cancel₀ p hps.ne'
  let H := lpNorm h (ENNReal.ofReal p) μ
  have hH0 : 0 ≤ H := lpNorm_nonneg
  by_cases hHz : H = 0
  · refine ⟨0, MemLp.zero, ?_, ?_, ?_⟩
    · simp
    · simp only [Pi.zero_apply, mul_zero]
      exact integrable_zero _ _ _
    · simp only [Pi.zero_apply, mul_zero, integral_zero]
      change (0 : ℂ) = (H : ℂ)
      rw [hHz, Complex.ofReal_zero]
  have hH : 0 < H := lt_of_le_of_ne hH0 (Ne.symm hHz)
  let k : α → ℂ := fun x => complexNormingPower p (h x)
  have hkmeas : AEStronglyMeasurable k μ := by
    have hhMeas := hh.aestronglyMeasurable.aemeasurable
    have hpowMeas := hhMeas.norm.pow_const (p - 1)
    apply AEMeasurable.aestronglyMeasurable
    dsimp only [k, complexNormingPower]
    fun_prop
  have hknorm (x : α) : ‖k x‖ = ‖h x‖ ^ (p - 1) := norm_complexNormingPower hp _
  have hpow : MemLp (fun x => ‖h x‖ ^ (p - 1)) (ENNReal.ofReal q) μ := by
    have h := hh.norm_rpow_div (ENNReal.ofReal (p - 1))
    rw [ENNReal.toReal_ofReal hps.le, ← ENNReal.ofReal_div_of_pos hps] at h
    exact h
  have hk : MemLp k (ENNReal.ofReal q) μ := hpow.congr_norm hkmeas
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hknorm])
  have hmul : ENNReal.ofReal q * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul hq0.le, hqmul]
  have hK : lpNorm k (ENNReal.ofReal q) μ = H ^ (p - 1) := by
    rw [← toReal_eLpNorm, eLpNorm_congr_norm_ae hkmeas hpow.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [hknorm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])]
    rw [eLpNorm_norm_rpow h hh.aestronglyMeasurable hps, hmul, ← ENNReal.toReal_rpow]
    rfl
  let c : ℂ := ((H ^ (p - 1) : ℝ) : ℂ)⁻¹
  let g : α → ℂ := c • k
  have hA : 0 < H ^ (p - 1) := Real.rpow_pos_of_pos hH _
  have hg : MemLp g (ENNReal.ofReal q) μ := hk.const_smul c
  have hgnorm : lpNorm g (ENNReal.ofReal q) μ = 1 := by
    rw [show g = c • k from rfl, lpNorm_const_smul, hK]
    simp [c, Real.norm_eq_abs, abs_of_pos hA, hA.ne']
  have hhc : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 :=
    hhc.ennrealOfReal
  have hInt : Integrable (fun x => h x * g x) μ := hh.integrable_mul hg
  have hpair (x : α) : h x * g x = c * (‖h x‖ ^ p : ℝ) := by
    change h x * (c * k x) = _
    rw [mul_left_comm, mul_complexNormingPower hp]
  have hnormint : (∫ x, ‖h x‖ ^ p ∂μ) = H ^ p := by
    have hnorm := lpNorm_eq_integral_norm_rpow_toReal
      (show ENNReal.ofReal p ≠ 0 by positivity) ENNReal.ofReal_ne_top hh.aestronglyMeasurable
    rw [ENNReal.toReal_ofReal hp0.le] at hnorm
    rw [show H = (∫ x, ‖h x‖ ^ p ∂μ) ^ p⁻¹ from hnorm]
    rw [← Real.rpow_mul (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)),
      inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  refine ⟨g, hg, hgnorm.le, hInt, ?_⟩
  simp_rw [hpair]
  rw [integral_const_mul, integral_complex_ofReal, hnormint]
  dsimp only [c]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_sub_one hH.ne']
  field_simp
  rfl

end MeasureTheory
