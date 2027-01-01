/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalProportionalRowRadiusCount

/-! # Counted covers of points with small radius along the prescribed physical rows -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair RicciFlow.Bamler.Structure
open DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
  (full : Q.times = Iic h) (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)


/-- A single fraction and counting constant work on the entire window. Each point in the
covered set is allowed its own representatives on the same prescribed closed sequence. -/
theorem original_window_power_cover_of_small_row_limsup
    (hpoint : Q.HasSingletonSlice h) (hdim : Module.finrank ℝ E = 4)
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    (s : Iio h) (A d : ℝ≥0) (hd : 2 < d) :
    ∃ K : ℝ, 0 < K ∧ ∃ c : ℝ≥0, 0 < c ∧ ∀ r : ℝ≥0, 0 < r → r < 1 →
      ∀ D : Set (closedLimitStrictPast Q full).SpaceTime,
      (∀ w ∈ D, ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime,
        y none = closedPastOriginalPoint Q full w ∧
        P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        limsup (fun i => P.rowCurvatureRadius i (y (some i))) atTop < (c * r : ℝ≥0)) →
      ∃ C : Finset Q.flow.SpaceTime, (C.card : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ)) ∧
        closedPastOriginalPoint Q full '' (D ∩ closedPastPoleCoverWindow Q full p s A) ⊆
          ⋃ z ∈ C, Q.flow.starBall z r := by
  obtain ⟨K, hK, c, hc, rows⟩ := P.original_row_proportional_radius_power_covers hdim h17
    hthree s A d hd
  refine ⟨K, hK, c, hc, ?_⟩
  intro r hr small D reps
  obtain ⟨k, count, cover⟩ := rows r hr small
  obtain ⟨C, inc, card⟩ := P.exists_pole_window_cover_of_row_covers full p hpoint s A r hr k D
    (fun i => {z | P.rowCurvatureRadius i z ≤ (c * r : ℝ≥0)}) (by
      intro w hw
      obtain ⟨y, eq, conv, rad⟩ := reps w hw
      exact ⟨y, eq, conv, (eventually_lt_of_limsup_lt rad).mono fun _ hi => hi.le⟩) cover
  exact ⟨C, (Nat.cast_le.mpr card).trans count, inc⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
