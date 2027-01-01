/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryAllCenterWindowShell
import RicciFlow.Bamler.MetricFlow.StarDimension

/-! # Moving an original finite P-star cover into the strict past

Original covering centers may lie at the terminal time. Actual earlier
H-centers replace them without increasing their number. The doubled balls
use the original transition kernels restricted to the strict past.
-/
noncomputable section
open Set Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.VolumeDichotomy
open scoped NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.Closing

/-- A finite radius-r cover in the original closed time domain induces a
finite radius-2r cover on the literal strict-past restriction, with no larger
cardinality. Terminal centers are allowed in the supplied cover. -/
theorem splittingTrajectory_strictPast_cover_of_original_cover
    {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
    {H : ℝ≥0} (hH : Q.flow.IsHConcentrated H)
    (A : Set Q.flow.SpaceTime) (s : Finset Q.flow.SpaceTime)
    {r : ℝ≥0} (hr : 0 < r) (hrsmall : r ≤ 1 / 4)
    (hcover : A ⊆ ⋃ z ∈ s, Q.flow.starBall z r) :
    let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
    let F := Q.flow.restrict ι
    let inc : F.SpaceTime → Q.flow.SpaceTime :=
      fun y => (Q.flow.restrictSpaceTimeEquiv ι y).val
    ∃ c : Finset F.SpaceTime, c.card ≤ s.card ∧
      (∀ z ∈ c, F.IsStarCoverBall (1 / 2) (z, 2 * r)) ∧
      inc ⁻¹' A ⊆ ⋃ z ∈ c, F.starBall z (2 * r) := by
  classical
  intro ι F inc
  have hxbase (x : Q.flow.SpaceTime) :
      (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Q.times :=
    full.ge (mem_Iic.mpr ((sub_le_self _ (r ^ 2).coe_nonneg).trans
      (mem_Iic.mp (full.le x.time.2))))
  have hlocal (x : Q.flow.SpaceTime) : ∃ z : F.SpaceTime,
      (inc z).time < x.time ∧ inc z ∈ Q.flow.parabolicBall x r (hxbase x) := by
    obtain ⟨t, ht, y, _margin, _center, hy⟩ :=
      splittingTrajectory_exists_earlier_center_with_margin Q full hH x hr
    have hth : (t : ℝ) < h :=
      (show (t : ℝ) < (x.time : ℝ) from ht).trans_le
        (mem_Iic.mp (full.le x.time.2))
    exact ⟨⟨⟨t, hth⟩, y⟩, ht, hy⟩
  choose q hq using hlocal
  have hbase (x : Q.flow.SpaceTime) :
      ((q x).time : ℝ) - ((2 * r)^2 : ℝ≥0) ∈ Iio h :=
    (sub_le_self _ ((2 * r)^2).coe_nonneg).trans_lt (q x).time.2
  refine ⟨s.image q, Finset.card_image_le, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨by positivity, by nlinarith, hbase x⟩
  · intro y hy
    obtain ⟨x, hxs, hxy⟩ := mem_iUnion₂.mp (hcover hy)
    refine mem_iUnion₂.mpr ⟨q x, Finset.mem_image.mpr ⟨x, hxs, rfl⟩, ?_⟩
    rw [starBall_eq_parabolicBall (hbase x)]
    apply (mem_parabolicBall_restrict_iff Q.flow ι (q x) y (2 * r) (hbase x)).mpr
    rw [starBall_eq_parabolicBall (hxbase x)] at hxy
    exact Q.flow.parabolicBall_subset_reverse (inc (q x)) x r (hxbase x)
      (ι (hbase x)) (hq x).2 hxy

end RicciFlow.VolumeDichotomy.Closing
