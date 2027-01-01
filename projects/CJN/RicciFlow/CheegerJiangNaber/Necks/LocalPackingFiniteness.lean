/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingAtoms
import RicciFlow.CheegerJiangNaber.Necks.PackingBoundsContract

/-! Actual local finiteness and sigma-finiteness from admissible packing bounds.
Positive atoms and zero-radius centers are treated by different arguments. -/

noncomputable section
open Set Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal Topology
namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X} {N : NeckGeometry n k δ η p} {B : ℝ}

/-- Every center has a finite-mass open neighborhood: positive centers are
isolated finite atoms, while zero-radius centers have arbitrarily small
admissible scales. No all-small-scale upper estimate at an atom is used. -/
theorem HasAdmissibleNeckPackingBounds.exists_ball_packingMeasure_lt_top
    (h : HasAdmissibleNeckPackingBounds N B) (x : N.centers) :
    ∃ t : ℝ, 0 < t ∧ neckPackingMeasure k N.centers N.radius (ball (x : X) t) < ⊤ := by
  by_cases hx : 0 < N.radius x
  · exact N.exists_ball_packingMeasure_lt_top_of_positive x hx
  · have hz : N.radius x = 0 := le_antisymm (le_of_not_gt hx) zero_le
    have hxp : dist (x : X) p < 2 := N.centers_subset x.property
    let t := min (1 : ℝ) ((2 - dist (x : X) p) / 4)
    have ht : 0 < t := lt_min (by norm_num) (by linarith)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hbudget : dist (x : X) p + 2 * t ≤ 2 := by
      have hh : t ≤ (2 - dist (x : X) p) / 4 := min_le_right _ _
      linarith
    have hb : ball (x : X) (2 * t) ⊆ ball p 2 := by
      intro y hy
      have hyx : dist y (x : X) < 2 * t := hy
      have hh := dist_triangle y (x : X) p
      change dist y p < 2
      linarith
    have hu := (h.2 x ⟨t, ht.le⟩ ht (by rw [hz]; exact zero_le) ht1 hb).2
    exact ⟨t, ht, hu.trans_lt ENNReal.ofReal_lt_top⟩

/-- Compact sets of centers have finite actual packing mass. The proof
uses finite-mass neighborhoods, not an assumed Radon property. -/
theorem HasAdmissibleNeckPackingBounds.packingMeasure_compact_centers_lt_top
    (h : HasAdmissibleNeckPackingBounds N B) {K : Set X}
    (hK : IsCompact K) (hKC : K ⊆ N.centers) :
    neckPackingMeasure k N.centers N.radius K < ⊤ := by
  apply hK.measure_lt_top_of_nhdsWithin
  intro x hx
  obtain ⟨t, ht, hmass⟩ := h.exists_ball_packingMeasure_lt_top ⟨x, hKC hx⟩
  exact ⟨ball x t, nhdsWithin_le_nhds (ball_mem_nhds x ht), hmass⟩

/-- Every closed ball strictly inside the neck observation ball has finite
actual packing mass. Relative closedness of the centers supplies compactness;
no assertion about finite mass at the outer boundary is needed. -/
theorem HasAdmissibleNeckPackingBounds.packingMeasure_closedBall_lt_top
    (h : HasAdmissibleNeckPackingBounds N B) {R : ℝ} (hR : R < 2) :
    neckPackingMeasure k N.centers N.radius (closedBall p R) < ⊤ := by
  rw [← measure_inter_conull N.packingMeasure_compl_centers, inter_comm]
  exact h.packingMeasure_compact_centers_lt_top
    (N.compact_centers_inter_closedBall hR) inter_subset_left

/-- The actual packing measure is sigma-finite under S3. Compact interior
exhaustions have finite mass, and the complement of all centers is null.
The total mass near the outer boundary may still be infinite. -/
theorem HasAdmissibleNeckPackingBounds.sigmaFinite_packingMeasure
    (h : HasAdmissibleNeckPackingBounds N B) :
    SigmaFinite (neckPackingMeasure k N.centers N.radius) := by
  let A : ℕ → Set X := fun j => N.centersᶜ ∪ closedBall p (2 - 1 / ((j : ℝ) + 1))
  have hfinite (j : ℕ) : neckPackingMeasure k N.centers N.radius (A j) < ⊤ := by
    apply (measure_union_le _ _).trans_lt
    rw [N.packingMeasure_compl_centers, zero_add]
    apply h.packingMeasure_closedBall_lt_top
    have hh : 0 < 1 / ((j : ℝ) + 1) := by positivity
    linarith
  apply Measure.sigmaFinite_of_countable (countable_range A)
  · rintro _ ⟨j, rfl⟩
    exact hfinite j
  · rw [sUnion_range]
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ N.centers
    · have hxp : dist x p < 2 := N.centers_subset hx
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < 2 - dist x p by linarith)
      apply mem_iUnion.mpr
      refine ⟨j, Or.inr ?_⟩
      change dist x p ≤ 2 - 1 / ((j : ℝ) + 1)
      linarith
    · exact mem_iUnion.mpr ⟨0, Or.inl hx⟩

end CheegerJiangNaber
