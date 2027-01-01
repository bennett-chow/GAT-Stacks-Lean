/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingRestriction
import RicciFlow.MeasureTheory.Rectifiable.CompactGoodPiece
import RicciFlow.MeasureTheory.Rectifiable.BoundedChart
import RicciFlow.MeasureTheory.Rectifiable.NormalizedGoodPieces

/-! Compact good pieces from measurable limit charts, with the additional
packing-measure loss explicit. This does not construct the initial limit chart. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- A measurable bounded good chart can be replaced by an ambient compact
chart inside the same open ball. Its original chart restricts, and the
exceptional packing mass increases by less than the prescribed extra budget. -/
theorem exists_compact_good_piece (N : NeckGeometry n k δ η p)
    {x : X} {r : ℝ} {A : Set X}
    (hAS : A ⊆ zeroRadiusCenters N.centers N.radius ∩ ball x r)
    (hA : MeasurableSet A) (hchart : HasEuclideanChart k A)
    {B ε : ℝ≥0∞} (hB : B ≠ ⊤) (hε : ε ≠ 0)
    (hbound : neckPackingMeasure k N.centers N.radius
      ((zeroRadiusCenters N.centers N.radius ∩ ball x r) \ A) ≤ B) :
    ∃ K, K ⊆ zeroRadiusCenters N.centers N.radius ∩ ball x r ∧
      IsCompact K ∧ HasEuclideanChart k K ∧
      neckPackingMeasure k N.centers N.radius
        ((zeroRadiusCenters N.centers N.radius ∩ ball x r) \ K) < B + ε := by
  have hfin : neckPackingMeasure k N.centers N.radius A ≠ ⊤ := by
    rw [neckPackingMeasure_apply_of_subset_zeroRadiusCenters k
      N.measurable_zeroRadiusCenters (hAS.trans inter_subset_left)]
    exact (normalizedHausdorffMeasure_ne_top_iff k A).mpr
      (hchart.measure_ne_top_of_isBounded
        (isBounded_ball.subset (hAS.trans inter_subset_right)))
  obtain ⟨K, hKA, hK, hchartK, herror⟩ := hchart.exists_compact_good_subset
    (neckPackingMeasure k N.centers N.radius) hA hfin hB hε hbound
  exact ⟨K, hKA.trans hAS, hK, hchartK, herror⟩

end CheegerJiangNaber.NeckGeometry
