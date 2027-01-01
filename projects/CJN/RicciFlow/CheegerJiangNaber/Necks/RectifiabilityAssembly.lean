/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.PackingRestriction
import RicciFlow.CheegerJiangNaber.Necks.CenterTruncation
import RicciFlow.MeasureTheory.Rectifiable.NormalizedGoodPieces
import RicciFlow.MeasureTheory.Rectifiable.BoundedChart

/-! Fixed-tolerance rectifiability assembly for the actual zero-radius center
measure. Geometric existence of the good pieces is an explicit input. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- A finite-mass measurable portion of the zero-radius centers is rectifiable
if actual local good pieces leave a uniformly small packing-measure remainder.
The normalization loss is dimensional and explicit. -/
theorem rectifiable_of_local_good_pieces (N : NeckGeometry n k δ η p)
    {S : Set X} (hS : MeasurableSet S) (hS₀ : S ⊆ zeroRadiusCenters N.centers N.radius)
    (hfin : neckPackingMeasure k N.centers N.radius S ≠ ⊤)
    (C : ℝ≥0) (hC : 0 < C) (hCa : C < hausdorffVolumeNormalization k)
    {R : ℝ} (hR : 0 < R)
    (hlocal : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ A : Set X, A ⊆ S ∧ MeasurableSet A ∧ HasEuclideanChart k A ∧
        neckPackingMeasure k N.centers N.radius ((S ∩ ball x r) \ A) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    CountablyRectifiable k S := by
  have heq := neckPackingMeasure_apply_of_subset_zeroRadiusCenters k
    N.measurable_zeroRadiusCenters hS₀
  apply countablyRectifiable_of_local_good_pieces_normalized k hS (heq ▸ hfin) C hC hCa hR
  intro x hx r hr hrR
  obtain ⟨A, hAS, hAm, hAr, hAb⟩ := hlocal x hx r hr hrR
  refine ⟨A, hAS, hAm, hAr.countablyRectifiable hAm.nullMeasurableSet, ?_⟩
  rwa [neckPackingMeasure_apply_of_subset_zeroRadiusCenters k
    N.measurable_zeroRadiusCenters (sdiff_subset.trans (inter_subset_left.trans hS₀))] at hAb

/-- Interior truncation gives a uniform positive buffer for all centers of the
truncated set. Good charts may cross the truncation boundary: restricting the
chart preserves its metric bounds and does not enlarge the exceptional mass. -/
theorem rectifiable_zeroCenters_inter_closedBall_of_good_pieces
    (N : NeckGeometry n k δ η p) {ρ : ℝ} (hρ : ρ < 2)
    (hfin : neckPackingMeasure k N.centers N.radius
      (zeroRadiusCenters N.centers N.radius ∩ closedBall p ρ) ≠ ⊤)
    (C : ℝ≥0) (hC : 0 < C) (hCa : C < hausdorffVolumeNormalization k)
    (hlocal : ∀ x ∈ zeroRadiusCenters N.centers N.radius, ∀ r : ℝ, 0 < r →
      ball x (2 * r) ⊆ ball p 2 →
      ∃ A : Set X, A ⊆ zeroRadiusCenters N.centers N.radius ∩ ball x r ∧
        MeasurableSet A ∧ HasEuclideanChart k A ∧
        neckPackingMeasure k N.centers N.radius
          ((zeroRadiusCenters N.centers N.radius ∩ ball x r) \ A) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    CountablyRectifiable k (zeroRadiusCenters N.centers N.radius ∩ closedBall p ρ) := by
  let S := zeroRadiusCenters N.centers N.radius ∩ closedBall p ρ
  have hS : MeasurableSet S :=
    N.measurable_zeroRadiusCenters.inter isClosed_closedBall.measurableSet
  apply N.rectifiable_of_local_good_pieces hS inter_subset_left hfin C hC hCa
    (R := (2 - ρ) / 4) (by linarith)
  intro x hx r hr hrR
  have hbuffer : ball x (2 * r) ⊆ ball p 2 := by
    intro y hy
    have hxρ : dist x p ≤ ρ := hx.2
    have hyx : dist y x < 2 * r := hy
    have htriangle := dist_triangle y x p
    change dist y p < 2
    linarith
  obtain ⟨A, _, hAm, hAr, hAb⟩ := hlocal x hx.1 r hr hbuffer
  refine ⟨A ∩ S, inter_subset_right, hAm.inter hS, hAr.mono inter_subset_left, ?_⟩
  apply le_trans (measure_mono ?_) hAb
  intro y hy
  refine ⟨⟨hy.1.1.1, hy.1.2⟩, ?_⟩
  intro hyA
  exact hy.2 ⟨hyA, hy.1.1⟩

/-- The full zero-radius center set is rectifiable from buffered good pieces
at one fixed tolerance and finite mass on every interior truncation. A countable
rational-radius exhaustion handles centers arbitrarily close to the outer sphere.
This is the measure-theoretic assembly in 9.14, conditional on the geometric
good-piece and finiteness inputs. -/
theorem rectifiable_zeroCenters_of_buffered_good_pieces
    (N : NeckGeometry n k δ η p)
    (hfin : ∀ ρ : ℝ, ρ < 2 → neckPackingMeasure k N.centers N.radius
      (zeroRadiusCenters N.centers N.radius ∩ closedBall p ρ) ≠ ⊤)
    (C : ℝ≥0) (hC : 0 < C) (hCa : C < hausdorffVolumeNormalization k)
    (hlocal : ∀ x ∈ zeroRadiusCenters N.centers N.radius, ∀ r : ℝ, 0 < r →
      ball x (2 * r) ⊆ ball p 2 →
      ∃ A : Set X, A ⊆ zeroRadiusCenters N.centers N.radius ∩ ball x r ∧
        MeasurableSet A ∧ HasEuclideanChart k A ∧
        neckPackingMeasure k N.centers N.radius
          ((zeroRadiusCenters N.centers N.radius ∩ ball x r) \ A) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    CountablyRectifiable k (zeroRadiusCenters N.centers N.radius) := by
  have heq : zeroRadiusCenters N.centers N.radius =
      ⋃ q : {q : ℚ // (q : ℝ) < 2},
        zeroRadiusCenters N.centers N.radius ∩ closedBall p (q.1 : ℝ) := by
    ext x
    constructor
    · intro hx
      have hx2 : dist x p < 2 := by
        obtain ⟨y, _, rfl⟩ := hx
        exact N.centers_subset y.property
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hx2
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hx, hxq.le⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact hq.1
  rw [heq]
  apply CountablyRectifiable.iUnion
  intro q
  exact N.rectifiable_zeroCenters_inter_closedBall_of_good_pieces q.property
    (hfin _ q.property) C hC hCa hlocal

/-- The good-piece hypothesis itself supplies the local finite mass needed
above: bounded bi-Lipschitz charts have finite Hausdorff measure, and the
exceptional mass is finite. Thus no separate finiteness assumption is needed
for this fixed-tolerance version of the 9.13-to-9.14 assembly. -/
theorem rectifiable_zeroCenters_of_good_pieces
    (N : NeckGeometry n k δ η p)
    (C : ℝ≥0) (hC : 0 < C) (hCa : C < hausdorffVolumeNormalization k)
    (hlocal : ∀ x ∈ zeroRadiusCenters N.centers N.radius, ∀ r : ℝ, 0 < r →
      ball x (2 * r) ⊆ ball p 2 →
      ∃ A : Set X, A ⊆ zeroRadiusCenters N.centers N.radius ∩ ball x r ∧
        MeasurableSet A ∧ HasEuclideanChart k A ∧
        neckPackingMeasure k N.centers N.radius
          ((zeroRadiusCenters N.centers N.radius ∩ ball x r) \ A) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    CountablyRectifiable k (zeroRadiusCenters N.centers N.radius) := by
  let Z := zeroRadiusCenters N.centers N.radius
  let μ := neckPackingMeasure k N.centers N.radius
  have hZ : MeasurableSet Z := N.measurable_zeroRadiusCenters
  have hlocfin : ∀ x ∈ Z, ∃ r : ℝ, 0 < r ∧ (μ.restrict Z) (ball x r) ≠ ⊤ := by
    intro x hx
    have hx2 : dist x p < 2 := by
      obtain ⟨y, _, rfl⟩ := hx
      exact N.centers_subset y.property
    let r := (2 - dist x p) / 4
    have hr : 0 < r := by dsimp [r]; linarith
    have hbuffer : ball x (2 * r) ⊆ ball p 2 := by
      intro y hy
      have hyx : dist y x < 2 * r := hy
      have htriangle := dist_triangle y x p
      change dist y p < 2
      dsimp [r] at hyx
      linarith
    obtain ⟨A, hAS, _, hAr, hAb⟩ := hlocal x hx r hr hbuffer
    have hAfin : μ A ≠ ⊤ := by
      rw [show μ A = normalizedHausdorffMeasure k X A from
        neckPackingMeasure_apply_of_subset_zeroRadiusCenters k hZ
          (hAS.trans inter_subset_left)]
      exact (normalizedHausdorffMeasure_ne_top_iff k A).mpr
        (hAr.measure_ne_top_of_isBounded
          (isBounded_ball.subset (hAS.trans inter_subset_right)))
    have hrestfin : μ ((Z ∩ ball x r) \ A) ≠ ⊤ :=
      ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top
          (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne) hAb
    have hcover : Z ∩ ball x r ⊆ A ∪ ((Z ∩ ball x r) \ A) := by
      intro y hy
      by_cases hyA : y ∈ A
      · exact Or.inl hyA
      · exact Or.inr ⟨hy, hyA⟩
    refine ⟨r, hr, ?_⟩
    rw [Measure.restrict_apply isOpen_ball.measurableSet, inter_comm]
    exact ne_top_of_le_ne_top
      (ENNReal.add_lt_top.mpr ⟨hAfin.lt_top, hrestfin.lt_top⟩).ne
      ((measure_mono hcover).trans (measure_union_le _ _))
  apply N.rectifiable_zeroCenters_of_buffered_good_pieces ?_ C hC hCa hlocal
  intro ρ hρ
  have h := N.measure_zeroCenters_inter_closedBall_ne_top_of_local (μ.restrict Z) hρ hlocfin
  change (μ.restrict Z) (Z ∩ closedBall p ρ) ≠ ⊤ at h
  have hsub : Z ∩ closedBall p ρ ⊆ Z := inter_subset_left
  simpa only [Measure.restrict_apply' hZ, inter_eq_left.mpr hsub] using h

end CheegerJiangNaber.NeckGeometry
