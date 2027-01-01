/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMetric
import RicciFlow.MeasureTheory.WassersteinOne.DiracAmbient
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # H-center Gaussian decay in terms of the actual transition cost

Bamler I, arXiv v3, `Thm_HK_pointwise_Gaussian`, with epsilon one gives
center-distance denominator nine. The native H-center first-moment bound
converts it to denominator ten and a factor exp(H). This lemma does not
postulate or claim to prove the source pointwise Gaussian envelope itself.
-/
noncomputable section
open Set Metric MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy

private theorem gaussian_decay_change_center
    {τ H d w A k : ℝ} (hτ : 0 < τ) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (hw : 0 ≤ w) (hA : 0 ≤ A) (hm : w ≤ d + Real.sqrt (H * τ))
    (hk : k ≤ A * Real.exp (-d ^ 2 / (9 * τ))) :
    k ≤ A * Real.exp H * Real.exp (-w ^ 2 / (10 * τ)) := by
  have hs : (Real.sqrt (H * τ)) ^ 2 = H * τ :=
    Real.sq_sqrt (mul_nonneg hH hτ.le)
  have hsum : w ^ 2 ≤ (d + Real.sqrt (H * τ)) ^ 2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hm)
      (add_nonneg (add_nonneg hd (Real.sqrt_nonneg (H * τ))) hw)
    nlinarith only [hh]
  have hquad : 9 * w ^ 2 - 10 * d ^ 2 ≤ 90 * H * τ := by
    have hh := sq_nonneg (d / 3 - 3 * Real.sqrt (H * τ))
    nlinarith [hs, hsum, hh]
  have harg : -d ^ 2 / (9 * τ) ≤ H - w ^ 2 / (10 * τ) := by
    rw [le_sub_iff_add_le]
    have he : -d ^ 2 / (9 * τ) + w ^ 2 / (10 * τ) =
        (9 * w ^ 2 - 10 * d ^ 2) / (90 * τ) := by
      field_simp [hτ.ne']; ring
    rw [he]
    exact (div_le_iff₀ (by positivity : 0 < 90 * τ)).mpr (by nlinarith only [hquad])
  calc
    k ≤ A * Real.exp (-d ^ 2 / (9 * τ)) := hk
    _ ≤ A * Real.exp (H - w ^ 2 / (10 * τ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hA
    _ = A * Real.exp H * Real.exp (-w ^ 2 / (10 * τ)) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_div]
      ring

/-- Translating a genuine H-center first-moment bound to an arbitrary point
uses the same actual backward transition probability, including equal times. -/
theorem metricFlow_transition_cost_le_dist_add_sqrt_of_isHCenter
    {I : Set ℝ} (F : MetricFlow I) {H : ℝ≥0} {s t : I} (hst : s ≤ t)
    (x : F.Slice t) (z y : F.Slice s) (hz : F.IsHCenter H s t hst x z) :
    wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure
      (F.kernelProbability s t hst x) ≤
      ENNReal.ofReal (dist y z + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) := by
  calc
    _ ≤ wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure
        (Measure.dirac z).toProbabilityMeasure +
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          (F.kernelProbability s t hst x) := wassersteinOnePrimal_triangle _ _ _
    _ ≤ edist y z + ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) := by
      rw [wassersteinOnePrimal_dirac_dirac_of_borel]
      exact add_le_add le_rfl (F.wassersteinOnePrimal_le_of_isHCenter s t hst hz)
    _ = _ := by
      rw [edist_dist, ENNReal.ofReal_add dist_nonneg (Real.sqrt_nonneg _)]

/-- Any center Gaussian envelope becomes a Gaussian envelope in the primal
cost to the same actual backward transition probability. The center hypothesis
produces the required finite first moment; no moment is assumed separately. -/
theorem metricFlow_center_gaussian_bound_to_transition_cost
    {I : Set ℝ} (F : MetricFlow I) {H : ℝ≥0} {s t : I} (hst : s < t)
    (x : F.Slice t) (z y : F.Slice s) (hz : F.IsHCenter H s t hst.le x z)
    {A k : ℝ} (hA : 0 ≤ A)
    (hk : k ≤ A * Real.exp (-(dist z y) ^ 2 / (9 * ((t : ℝ) - s)))) :
    k ≤ A * Real.exp (H : ℝ) * Real.exp
      (-(wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure
        (F.kernelProbability s t hst.le x)).toReal ^ 2 / (10 * ((t : ℝ) - s))) := by
  let ν := F.kernelProbability s t hst.le x
  let w := wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure ν
  have hb := metricFlow_transition_cost_le_dist_add_sqrt_of_isHCenter F hst.le x z y hz
  have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (add_nonneg dist_nonneg (Real.sqrt_nonneg _))] at hm
  apply gaussian_decay_change_center (sub_pos.mpr hst) H.coe_nonneg dist_nonneg
    ENNReal.toReal_nonneg hA _ hk
  simpa only [dist_comm] using hm

end RicciFlow.VolumeDichotomy
