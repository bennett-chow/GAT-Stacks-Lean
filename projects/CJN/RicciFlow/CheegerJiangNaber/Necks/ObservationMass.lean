/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.NormalizedEntropyAverages

/-! Positive finite observation mass also in the inactive and large-radius cases. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {N : NeckGeometry n k δ η p} {B : ℝ}

/-- The actual averaging mass is positive and finite with inverse at most B
when B>=1. A base radius at most one is unnecessary: above that radius the
base atom supplies the same lower mass bound. -/
theorem HasAdmissibleNeckPackingBounds.averaging_domain_mass_of_one_le
    (h : HasAdmissibleNeckPackingBounds N B) (hB : 1 ≤ B) :
    0 < neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) ∧
    neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) < ⊤ ∧
    (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ ≤
      ENNReal.ofReal B := by
  let μ := neckPackingMeasure k N.centers N.radius
  have he : μ (N.centers ∩ ball p (15 / 8)) = μ (ball p (15 / 8)) := by
    rw [inter_comm, measure_inter_conull N.packingMeasure_compl_centers]
  have hl := h.lower_at_all_local_scales hB ⟨p, N.base_mem⟩ 1 (by norm_num) le_rfl
    (by simp only [NNReal.coe_one, mul_one]; exact subset_rfl)
  have hlo : ENNReal.ofReal B⁻¹ ≤ μ (N.centers ∩ ball p (15 / 8)) := by
    rw [he]
    apply le_trans (by simpa only [NNReal.coe_one, one_pow, mul_one] using hl)
    exact measure_mono (ball_subset_ball (by norm_num))
  refine ⟨(ENNReal.ofReal_pos.mpr (inv_pos.mpr h.1)).trans_le hlo, ?_, ?_⟩
  · rw [he]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (h.packingMeasure_closedBall_lt_top (by norm_num))
  · have hh := ENNReal.inv_le_inv' hlo
    simpa only [← ENNReal.ofReal_inv_of_pos (inv_pos.mpr h.1), inv_inv] using hh

/-- Under S3 the source observation average always has positive finite mass.
There is no active-center or radius-floor assumption and B need not be >=1. -/
theorem HasAdmissibleNeckPackingBounds.averaging_domain_mass_pos_finite
    (h : HasAdmissibleNeckPackingBounds N B) :
    0 < neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) ∧
    neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) < ⊤ := by
  have hh := (h.mono (le_max_left B 1)).averaging_domain_mass_of_one_le (le_max_right B 1)
  exact ⟨hh.1, hh.2.1⟩

end CheegerJiangNaber
