/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import RicciFlow.CheegerNaber2015.Laplacian.Topology.MetricSpace.SeparatedCover

/-! Packing and covering a bounded Euclidean axis with the sharp dimension exponent. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace Metric

/-- A packing by disjoint equal-radius open balls, including when the axis has dimension zero. -/
theorem card_le_of_axis_packing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (s : Finset E)
    (hs : ∀ x ∈ s, ‖x‖ ≤ R) (hsep : (s : Set E).Pairwise fun a b => 2 * r ≤ dist a b) :
    (s.card : ℝ) ≤ ((R + r) / r) ^ Module.finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hbig : 0 < R + r := add_pos_of_nonneg_of_pos hR hr
  have hdis : (s : Set E).PairwiseDisjoint (fun x => ball x r) := by
    intro a ha b hb hab
    exact ball_disjoint_ball (by simpa only [two_mul] using hsep ha hb hab)
  have hsub : (⋃ x ∈ s, ball x r) ⊆ ball 0 (R + r) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right, add_comm]
    exact add_le_add_left (hs x hx) _
  have h := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at h
  simp only [μ.addHaar_ball_of_pos _ hr, μ.addHaar_ball_of_pos _ hbig,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have H := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0 : E) zero_lt_one).ne'
    measure_ball_lt_top.ne).mp h
  have H' := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hbig.le _) H
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hr.le _)] at H'
  rw [div_pow, le_div_iff₀ (pow_pos hr _)]
  exact H'

/-- A mesh-s cover of a radius-R axis ball with the standard volume-ratio cardinal bound. -/
theorem exists_finset_axis_cover (k : ℕ) {R s : ℝ} (hR : 0 ≤ R) (hs : 0 < s) :
    ∃ t : Finset (EuclideanSpace ℝ (Fin k)), (t.card : ℝ) ≤ ((2 * R + s) / s) ^ k ∧
      ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ R → ∃ a ∈ t, dist x a ≤ s := by
  let E := EuclideanSpace ℝ (Fin k)
  let δ : ℝ≥0 := NNReal.mk s hs.le
  have hδ : δ ≠ 0 := (show (0 : ℝ≥0) < δ from hs).ne'
  obtain ⟨t, ht, hsep, hcover⟩ := (isCompact_closedBall (0 : E) R).exists_finset_isSeparated_isCover
    (r := δ) hδ
  refine ⟨t, ?_, ?_⟩
  · have H := card_le_of_axis_packing hR (half_pos hs) t (fun x hx => by
      simpa only [mem_closedBall, dist_zero_right] using ht hx) (by
      intro a ha b hb hab
      have hh := hsep ha hb hab
      have hh' : ENNReal.ofReal s < edist a b := by
        simpa only [δ, ENNReal.ofReal_eq_coe_nnreal hs.le] using hh
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs.le] at hh'
      linarith)
    have heq : (R + s / 2) / (s / 2) = (2 * R + s) / s := by field_simp
    simpa only [E, finrank_euclideanSpace_fin, heq] using H
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp ((isCover_iff_subset_iUnion_closedBall.mp hcover)
      (by simpa only [mem_closedBall, dist_zero_right] using hx))
    exact ⟨a, ha, hxa⟩

end Metric
