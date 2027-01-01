/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.DyadicEntropyAverages
import RicciFlow.CheegerJiangNaber.Necks.BufferPackingMass

/-! Outer normalization of the actual dyadic packing averages. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {N : NeckGeometry n k δ η p} {B : ℝ}

/-- The averaging domain has positive finite mass. Its inverse is at most B,
using the actual base center and S3 at radius one. -/
theorem HasAdmissibleNeckPackingBounds.averaging_domain_mass
    (h : HasAdmissibleNeckPackingBounds N B)
    (hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1) :
    0 < neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) ∧
    neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)) < ⊤ ∧
    (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ ≤
      ENNReal.ofReal B := by
  let μ := neckPackingMeasure k N.centers N.radius
  have he : μ (N.centers ∩ ball p (15 / 8)) = μ (ball p (15 / 8)) := by
    rw [inter_comm, measure_inter_conull N.packingMeasure_compl_centers]
  have hl := (h.2 ⟨p, N.base_mem⟩ 1 (by norm_num) hbase le_rfl
    (by simp only [NNReal.coe_one, mul_one]; exact subset_rfl)).1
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

/-- The fully normalized conditional dyadic estimate has coefficient
D^2*4^k*B^4. The comparison coefficient is obtained from a separate actual
positive locally finite measure. Entropy regularity and the budget remain
explicit inputs; this theorem does not assume the desired good set. -/
theorem HasAdmissibleNeckPackingBounds.average_dyadic_averages_le_of_growth
    (h : HasAdmissibleNeckPackingBounds N B) (hB : 1 ≤ B)
    {W : ℝ → X → ℝ} (hW : Measurable (Function.uncurry W))
    (hsmall : ∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128)
    (ν : Measure X) [ν.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts ν] {D : ℝ≥0}
    (hgrowth : ∀ x, ν (closedBall x (2 + 1 / 128)) ≤
      (D : ℝ≥0∞) * ν (closedBall x ((1 / 128) / 3))) {ε : ℝ}
    (hmono : ∀ x : N.centers, (x : X) ∈ ball p (31 / 16) →
      AntitoneOn (fun t => W t (x : X)) (Ioc 0 2))
    (hbudget : ∀ x : N.centers, (x : X) ∈ ball p (31 / 16) → ∃ L : ℝ,
      (∀ t : ℝ, 0 < t → (N.radius x : ℝ) ^ 2 / 4 ≤ t → t ≤ 2 → W t (x : X) ≤ L) ∧
      L - radiusTruncatedFunction W N.extendedRadius (2 * dyadicScale 5 ^ 2) (x : X) ≤ ε) :
    (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
      (∫⁻ x in N.centers ∩ ball p (15 / 8),
        ∑' j : ℕ, N.truncatedBallAverage W (dyadicScale (5 + j)) x
          ∂neckPackingMeasure k N.centers N.radius) ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 * (4 : ℝ) ^ k * B ^ 4) * ENNReal.ofReal ε := by
  have hbase : N.radius ⟨p, N.base_mem⟩ ≤ 1 := by
    exact_mod_cast (show (N.radius ⟨p, N.base_mem⟩ : ℝ) ≤ 1 by
      linarith [hsmall ⟨p, N.base_mem⟩])
  have hinv := (h.averaging_domain_mass hbase).2.2
  have hmass := h.packingMeasure_buffer_le_of_growth hsmall ν hgrowth
  have hsum := h.lintegral_dyadic_averages_le_of_entropy_budget hB hW hsmall hmono hbudget
  apply (mul_le_mul' hinv (hsum.trans (mul_le_mul' le_rfl hmass))).trans
  apply le_of_eq
  calc
    _ = (ENNReal.ofReal B * ENNReal.ofReal (B ^ 2 * (4 : ℝ) ^ k) *
        ENNReal.ofReal ((D : ℝ) ^ 2 * B)) * ENNReal.ofReal ε := by ring
    _ = _ := by
      rw [← ENNReal.ofReal_mul h.1.le,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ B * (B ^ 2 * (4 : ℝ) ^ k))]
      congr 2
      ring

end CheegerJiangNaber
