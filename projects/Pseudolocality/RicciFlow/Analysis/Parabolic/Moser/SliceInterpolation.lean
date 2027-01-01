/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Holder.Weighted
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dimension-safe spatial interpolation for the local parabolic iteration -/
noncomputable section
open MeasureTheory Filter
namespace RicciFlow.Analysis.Parabolic
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A concrete spatial Sobolev bound gives the parabolic exponent gain. Both
integrability and the integral bound are retained; the exponent dimension is
independent of any geometric dimension and the ambient measure may be infinite. -/
theorem parabolic_slice_interpolation_of_sobolev
    {v : X → ℝ} {ν S E : ℝ} (hν : 2 < ν)
    (hv : AEStronglyMeasurable v μ) (h2 : Integrable (fun x => v x ^ 2) μ)
    (hq : Integrable (fun x => |v x| ^ (2 * ν / (ν - 2))) μ)
    (hsob : (∫ x, |v x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤ S * E) :
    Integrable (fun x => |v x| ^ (2 + 4 / ν)) μ ∧
      (∫ x, |v x| ^ (2 + 4 / ν) ∂μ) ≤
        S * E * (∫ x, v x ^ 2 ∂μ) ^ (2 / ν) := by
  have hν0 : 0 < ν := by linarith
  have hν2 : 0 < ν - 2 := by linarith
  have hq0 : 0 < 2 * ν / (ν - 2) := div_pos (mul_pos (by norm_num) hν0) hν2
  have hgain : 2 ≤ 2 + 4 / ν := le_add_of_nonneg_right (div_nonneg (by norm_num) hν0.le)
  have hgainq : 2 + 4 / ν ≤ 2 * ν / (ν - 2) := by
    apply (le_div_iff₀ hν2).2
    apply (mul_le_mul_iff_right₀ hν0).1
    field_simp
    nlinarith
  have hi : Integrable (fun x => |v x| ^ (2 + 4 / ν)) μ := by
    apply (h2.add hq).mono'
      ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 + 4 / ν)).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable hv))
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    change |v x| ^ (2 + 4 / ν) ≤ v x ^ 2 + |v x| ^ (2 * ν / (ν - 2))
    by_cases hx : |v x| ≤ 1
    · have hh := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (v x)) hx
        (by norm_num : (0 : ℝ) ≤ 2) hgain
      rw [Real.rpow_two, sq_abs] at hh
      exact hh.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hgainq).trans
        (le_add_of_nonneg_left (sq_nonneg _))
  refine ⟨hi, ?_⟩
  have hn := lpNorm_eq_integral_norm_rpow_toReal
    (p := ENNReal.ofReal (2 * ν / (ν - 2)))
    (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal hq0.le] at hn
  simp only [Real.norm_eq_abs] at hn
  have hA : 0 ≤ ∫ x, |v x| ^ (2 * ν / (ν - 2)) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hnorm : lpNorm v (ENNReal.ofReal (2 * ν / (ν - 2))) μ ^ 2 =
      (∫ x, |v x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) := by
    rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hA]
    congr 1
    norm_num
    field_simp
  have h := DifferentialGeometry.Integral.critical_sobolev_interpolation hν hv h2 hq
  rw [hnorm] at h
  have hmass : 0 ≤ (∫ x, v x ^ 2 ∂μ) ^ (2 / ν) :=
    Real.rpow_nonneg (integral_nonneg fun x => sq_nonneg _) _
  exact h.trans ((mul_le_mul_of_nonneg_left hsob hmass).trans_eq (mul_comm _ _))

end RicciFlow.Analysis.Parabolic
