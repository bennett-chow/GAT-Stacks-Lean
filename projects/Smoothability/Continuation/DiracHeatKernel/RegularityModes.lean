import Continuation.DiracHeatSummability.CompletedEvaluationSummability

/-! Canonical regularity representatives of the original complete energy basis.
These are completed representatives; no smooth-eigenvector premise is used. -/
noncomputable section
open MeasureTheory
namespace IndexTheory.SpinCIndex

variable {ι H G X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G]

section Core
variable [Module ℂ G]

/-- Rescale the original resolvent-power lift of each original basis vector. -/
def resolventPowerMode (e : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (Q : H →L[ℂ] G) (p : ℕ) (j : ι) : G :=
  (((rate j + 1) ^ p : ℝ) : ℂ) • Q (e j)

/-- The canonical regularity representative projects to the exact original mode. -/
theorem resolventPowerMode_inclusion
    (e : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (R : H →L[ℂ] H) (hR : ∀ j, R (e j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • e j)
    (J : G →L[ℂ] H) (Q : H →L[ℂ] G) (p : ℕ) (hQ : J.comp Q = R ^ p) (j : ι) :
    J (resolventPowerMode e rate Q p j) = e j := by
  have hpow (n : ℕ) : (R ^ n) (e j) = (((rate j + 1 : ℝ) : ℂ)⁻¹) ^ n • e j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change R ((R ^ n) (e j)) = _
      rw [ih, map_smul, hR, smul_smul, pow_succ]
  have h := DFunLike.congr_fun hQ (e j)
  change J (Q (e j)) = (R ^ p) (e j) at h
  have hn : ((rate j + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hrate j]))
  rw [resolventPowerMode, map_smul, h, hpow, smul_smul, Complex.ofReal_pow,
    ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_smul]

end Core

section Bounds
variable [NormedSpace ℂ G]
  {B : X → Type*} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]

/-- Uniform bounded evaluation gives the precise polynomial mode bound. -/
theorem norm_evaluate_resolventPowerMode_le
    (e : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (Q : H →L[ℂ] G) (p : ℕ) (ev : ∀ x, G →L[ℂ] B x)
    (A : ℝ) (hA : 0 ≤ A) (hev : ∀ x w, ‖ev x w‖ ≤ A * ‖w‖)
    (C : ℝ) (hQ : ∀ w, ‖Q w‖ ≤ C * ‖w‖) (j : ι) (x : X) :
    ‖ev x (resolventPowerMode e rate Q p j)‖ ≤ (A * C) * (rate j + 1) ^ p := by
  have hp : 0 ≤ (rate j + 1) ^ p := pow_nonneg (by linarith [hrate j]) _
  calc
    _ ≤ A * ‖resolventPowerMode e rate Q p j‖ := hev x _
    _ = A * ((rate j + 1) ^ p * ‖Q (e j)‖) := by
      rw [resolventPowerMode, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hp]
    _ ≤ A * ((rate j + 1) ^ p * (C * ‖e j‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ _) hp) hA
    _ = _ := by rw [e.orthonormal.norm_eq_one]; ring
end Bounds
end IndexTheory.SpinCIndex

namespace HilbertBasis
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A resolvent power exactly cancels the shifted polynomial weight on each original mode. -/
theorem resolventPower_scaled_mode (e : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (hrate : ∀ j, 0 ≤ rate j) (R : H →L[ℂ] H)
    (hR : ∀ j, R (e j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • e j) (p : ℕ) (j : ι) :
    (R ^ p) ((((rate j + 1) ^ p : ℝ) : ℂ) • e j) = e j := by
  have hpow (n : ℕ) : (R ^ n) (e j) = (((rate j + 1 : ℝ) : ℂ)⁻¹) ^ n • e j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change R ((R ^ n) (e j)) = _
      rw [ih, map_smul, hR, smul_smul, pow_succ]
  have hn : ((rate j + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hrate j]))
  rw [map_smul, hpow, smul_smul, Complex.ofReal_pow, ← mul_pow,
    mul_inv_cancel₀ hn, one_pow, one_smul]
end HilbertBasis
