/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PositiveSourceTimeMonotonicity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The scalar endpoint inequality with an integrable interior source -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A lower bound on the distributional derivative supplies the full
endpoint comparison. Source continuity is required only at interior times. -/
theorem positiveSource_endpoints_of_distributional_derivative
    {l h : ℝ} (hlh : l < h) {F Q : ℝ → ℝ} (hF : ContinuousOn F (Icc l h))
    (hQ : ContinuousOn Q (Ioo l h)) (hQi : IntegrableOn Q (Icc l h))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo l h → (∀ t, 0 ≤ η t) →
      (∫ t in Icc l h, F t*deriv η t) + (∫ t in Icc l h, Q t*η t) ≤ 0) :
    F l + (∫ t in Icc l h, Q t) ≤ F h := by
  let P := fun x => ∫ t in l..x, Q t
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hlh.le).mpr hQi
  have hP : ContinuousOn P (Icc l h) := by
    simpa only [uIcc_of_le hlh.le] using
      intervalIntegral.continuousOn_primitive_interval' hi (a := l) left_mem_uIcc
  have hD (t : ℝ) (ht : t ∈ Ioo l h) : HasDerivAt P (Q t) t := by
    have hit := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1.le).mpr
      (hQi.mono_set (Icc_subset_Icc le_rfl ht.2.le))
    exact intervalIntegral.integral_hasDerivAt_right hit
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hQ t ht) (hQ.continuousAt
        (isOpen_Ioo.mem_nhds ht))
  have hle := positiveSource_endpoints_of_distributional_monotonicity hlh (hF.sub hP) (by
    intro η hη hc hts hpos
    have hηd := (contDiff_infty_iff_deriv.mp hη).2.continuous
    have hηL : η l = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl l) (hts h).1)
    have hηH : η h = 0 := image_eq_zero_of_notMem_tsupport (fun h' => (lt_irrefl h) (hts h').2)
    have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (show ContinuousOn P (uIcc l h) by simpa only [uIcc_of_le hlh.le] using hP)
      hη.continuous.continuousOn (fun t ht => hD t (by
        simpa only [min_eq_left hlh.le,max_eq_right hlh.le] using ht))
      (fun t _ => ((hη.differentiable (by simp)) t).hasDerivAt) hi (hηd.intervalIntegrable _ _)
    simp only [hηH,hηL,mul_zero,sub_zero,zero_sub,intervalIntegral.integral_of_le hlh.le,
      ← integral_Icc_eq_integral_Ioc] at hp
    have hh := hweak η hη hc hts hpos
    simp_rw [Pi.sub_apply,sub_mul]
    change (∫ t in Icc l h, (F*deriv η) t-(P*deriv η) t) ≤ 0
    rw [integral_sub ((hF.mul hηd.continuousOn).integrableOn_compact isCompact_Icc)
      ((hP.mul hηd.continuousOn).integrableOn_compact isCompact_Icc)]
    change (∫ t in Icc l h, F t*deriv η t)-(∫ t in Icc l h, P t*deriv η t) ≤ 0
    rw [hp]
    linarith)
  simp only [Pi.sub_apply,P,intervalIntegral.integral_same,sub_zero,
    intervalIntegral.integral_of_le hlh.le,← integral_Icc_eq_integral_Ioc] at hle
  linarith

end RicciFlow.VolumeDichotomy
