/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time integration of local energy with a bottom-vanishing cutoff -/
open MeasureTheory Set
namespace RicciFlow.Analysis.Parabolic

/-- An interior differential energy inequality gives the full endpoint energy
and integrated dissipation. Only continuity is required at the two time faces;
no integrability or endpoint derivative of the energy derivative is assumed. -/
theorem energy_time_cutoff_integral_le
    {F D G C χ χ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hχ : ContinuousOn χ (Icc a b))
    (hχ' : ContinuousOn χ' (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt F (D t) t)
    (hdχ : ∀ t ∈ Ioo a b, HasDerivAt χ (χ' t) t)
    (hG : IntegrableOn G (Icc a b)) (hC : IntegrableOn C (Icc a b))
    (hineq : ∀ t ∈ Ioo a b, D t + G t ≤ C t)
    (hbottom : χ a = 0) :
    χ b ^ 2 * F b + (∫ t in a..b, χ t ^ 2 * G t) ≤
      (∫ t in a..b, χ t ^ 2 * C t + 2 * χ t * χ' t * F t) := by
  have hGC : IntegrableOn (fun t => χ t ^ 2 * G t) (Icc a b) :=
    hG.continuousOn_mul (hχ.pow 2) isCompact_Icc
  have hCC : IntegrableOn (fun t => χ t ^ 2 * C t) (Icc a b) :=
    hC.continuousOn_mul (hχ.pow 2) isCompact_Icc
  have hforce : IntegrableOn (fun t => 2 * χ t * χ' t * F t) (Icc a b) :=
    (((hχ.const_mul 2).mul hχ').mul hF).integrableOn_Icc
  have hright := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    ((hχ.pow 2).mul hF)
    (fun t ht => (((hdχ t ht).pow 2).mul (hD t ht)).hasDerivWithinAt)
    ((hCC.add hforce).sub hGC) (fun t ht => ?_)
  · have hgi : IntervalIntegrable (fun t => χ t ^ 2 * G t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hGC
    have hri : IntervalIntegrable (fun t => χ t ^ 2 * C t +
        2 * χ t * χ' t * F t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact hCC.add hforce
    simp only [Pi.sub_apply, Pi.add_apply] at hright
    rw [intervalIntegral.integral_sub hri hgi] at hright
    simp only [Pi.mul_apply, Pi.pow_apply, hbottom, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero] at hright
    linarith only [hright]
  · have hm := mul_le_mul_of_nonneg_left (hineq t ht) (sq_nonneg (χ t))
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    nlinarith only [hm]

end RicciFlow.Analysis.Parabolic
