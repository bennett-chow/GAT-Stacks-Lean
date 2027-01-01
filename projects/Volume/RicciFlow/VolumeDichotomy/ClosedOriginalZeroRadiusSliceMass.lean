/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRowRadiusPowerCount
import RicciFlow.VolumeDichotomy.RegularSliceTransitionMass

/-! # Zero mass of the original vanishing-radius locus on each strictly earlier slice

This set records the existence of a converging representative with radius tending
to zero. The representative uses the original comparison and may vary in time.
The covering argument uses no identification of the set with the singular locus.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The original radius degenerates along some representative of this strict-past point. -/
def originalZeroRadiusLocus (full : Q.times = Iic h) :
    Set (closedLimitStrictPast Q full).SpaceTime :=
  {w | ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime, y none = closedPastOriginalPoint Q full w ∧
    P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
    limsup (fun n => P.rowCurvatureRadius n (y (some n))) atTop = 0}

/-- The entire original vanishing-radius locus has parabolic dimension at most two. -/
theorem original_zero_radius_star_dimension (hdim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    (closedLimitStrictPast Q full).starMinkowskiDim (P.originalZeroRadiusLocus full) ≤ 2 := by
  obtain ⟨p⟩ := Q.nonempty_slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
  apply closedPast_starMinkowskiDim_le_of_pole_covers Q full hH p
  intro s A d hd
  obtain ⟨K, hK, rows⟩ := P.rowLowRadiusPowerCovers_of_closed_regularity hdim h17 hthree s A d hd
  refine ⟨K, hK, ?_⟩
  intro r hr small
  obtain ⟨τ, k, hτ, card, cover⟩ := rows r hr small
  obtain ⟨C, hit, bound⟩ := P.exists_pole_window_cover_of_row_covers full p hpole s A r hr k
    (P.originalZeroRadiusLocus full) (fun n => {z | P.rowCurvatureRadius n z ≤ τ}) (by
      rintro w ⟨y, eq, conv, zero⟩
      refine ⟨y, eq, conv, ?_⟩
      exact (eventually_lt_of_limsup_lt (zero.trans_lt (ENNReal.coe_pos.mpr hτ))).mono
        (fun _ hi => hi.le)) cover
  exact ⟨C, hit, (Nat.cast_le.mpr bound).trans card⟩

/-- Almost every earlier point for every actual later kernel avoids the entire
original zero-radius locus. This applies also to the distinguished terminal pole. -/
theorem original_zero_radius_slice_measure (hdim : Module.finrank ℝ E = 4)
    (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (s : Iio h) :
    let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr (mem_Iio.mp s.2).le)⟩
    let S := {y | (⟨s, y⟩ : (closedLimitStrictPast Q full).SpaceTime) ∈
      P.originalZeroRadiusLocus full}
    (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)) S = 0 ∧
      ∀ (t : Q.times) (hst : τ < t) (x : Q.flow.Slice t), Q.flow.kernel τ t hst.le x S = 0 := by
  intro τ S
  let ι : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  let F := closedLimitStrictPast Q full
  let μ := (Q.conjugate.probability τ : Measure (Q.flow.Slice τ))
  have dim := P.original_zero_radius_star_dimension hdim full hpole hH h17 hthree
  have hd := (IsHConcentrated.restrict Q.flow hH ι).starHausdorffDim_le_starMinkowskiDim
    (P.originalZeroRadiusLocus full)
  have null := starHausdorffMeasure_eq_zero_of_starHausdorffDim_lt
    (hd.trans_lt (dim.trans_lt (by norm_num : (2 : ℝ≥0∞) < (4 : ℝ≥0))))
  obtain ⟨C, hC, balls⟩ := P.strictPast_slice_star_mass hdim full hH s.2
  have bound := slice_measure_le_starHausdorffMeasure (F := F) μ (t := s) (d := 4)
    (by norm_num : (0 : ℝ≥0) < 1 / 2) hC balls (P.originalZeroRadiusLocus full)
  have nullF : F.starHausdorffMeasure 4 (P.originalZeroRadiusLocus full) = 0 := null
  rw [nullF, mul_zero] at bound
  have hz : μ S = 0 := nonpos_iff_eq_zero.mp bound
  exact ⟨hz, fun t hst x => closedLine_kernel_absolutelyContinuous_distinguished
    Q.flow Q.conjugate τ t hst x hz⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
