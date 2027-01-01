/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationCoverTransfer
import RicciFlow.VolumeDichotomy.ClosedPoleCoversRegularTimes
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # Singular covers from curvature-radius estimates on the original sources -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The curvature radius on the original metric, evaluated at the original
point of the heat-kernel support, on the original closed time slab. -/
def rowCurvatureRadius (n : ℕ) (z : (P.poleRows (some n)).flow.SpaceTime) : ℝ≥0∞ :=
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth n) h hh) :=
    {base := {metric := P.metric n}}
  curvatureRadius S z.point.val z.time

/-- The geometric regularity step on the specified comparison. A positive
limsup of the source radii must give a chart of the original dimension
at the limiting strict-past point. Only eventual same-time sequences enter. -/
def RegularOfPositiveRowRadius (full : Q.times = Iic h) : Prop :=
  ∀ (w : (closedLimitStrictPast Q full).SpaceTime)
    (y : ∀ o, (P.poleRows o).flow.SpaceTime), y none = closedPastOriginalPoint Q full w →
      P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
      (∀ᶠ n in atTop, ((y (some n)).time : ℝ) = w.time) →
      0 < limsup (fun n => P.rowCurvatureRadius n (y (some n))) atTop →
      (closedLimitStrictPast Q full).HasLocalDimension w (Module.finrank ℝ E)

/-- Closed-flow quantitative covering, with the constant chosen before the
radius. The curvature threshold can depend on that radius; no limiting
curvature radius or singular-set cover is part of this hypothesis. -/
def RowLowRadiusPowerCovers : Prop :=
  ∀ (s : Iio h) (A d : ℝ≥0), 2 < d → ∃ K : ℝ, 0 < K ∧
    ∀ r : ℝ≥0, 0 < r → r < 1 → ∃ (τ : ℝ≥0) (k : ℕ), 0 < τ ∧
      (k : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ)) ∧ P.RowWindowCover s A r k
        (fun n => {z | P.rowCurvatureRadius n z ≤ τ})

/-- At every singular point the actual source representatives eventually
lie in every positive radius sublevel on the same closed rows. -/
theorem exists_singular_row_points (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hreg : P.RegularOfPositiveRowRadius full) (w : (closedLimitStrictPast Q full).SpaceTime)
    (hw : ¬(closedLimitStrictPast Q full).HasLocalDimension w (Module.finrank ℝ E)) :
    ∃ y : ∀ o, (P.poleRows o).flow.SpaceTime, y none = closedPastOriginalPoint Q full w ∧
      P.comparison.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
      ∀ τ : ℝ≥0, 0 < τ → ∀ᶠ n in atTop, P.rowCurvatureRadius n (y (some n)) ≤ τ := by
  obtain ⟨y, heq, hy, ht⟩ := P.exists_row_point_at_same_time hH (closedPastOriginalPoint Q full w)
  have hz : limsup (fun n => P.rowCurvatureRadius n (y (some n))) atTop ≤ 0 :=
    le_of_not_gt (fun hpos => hw (hreg w y heq hy ht hpos))
  refine ⟨y, heq, hy, fun τ hτ => ?_⟩
  exact (eventually_lt_of_limsup_lt (hz.trans_lt (ENNReal.coe_pos.mpr hτ))).mono
    (fun _ hn => hn.le)

/-- Source comparands, exponents and terminal pole all survive the passage
to the limit. This is the covering conclusion used for the strict-past dimension. -/
theorem singular_pole_covers_of_row_radius
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpoint : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4)) (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (hreg : P.RegularOfPositiveRowRadius full) (hc : P.RowLowRadiusPowerCovers)
    (s : Iio h) (A d : ℝ≥0) (hd : 2 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ≥0, 0 < r → r < 1 → ∃ C : Finset Q.flow.SpaceTime,
      (closedPastOriginalPoint Q full '' ({w | ¬(closedLimitStrictPast Q full).HasLocalDimension
        w 4} ∩ closedPastPoleCoverWindow Q full p s A) ⊆ ⋃ c ∈ C, Q.flow.starBall c r) ∧
      (C.card : ℝ) ≤ K * (r : ℝ) ^ (-(d : ℝ)) := by
  obtain ⟨K, hK, hrad⟩ := hc s A d hd
  refine ⟨K, hK, fun r hr hr' => ?_⟩
  obtain ⟨τ, k, hτ, hk, hC⟩ := hrad r hr hr'
  obtain ⟨C, hh', hcard⟩ := P.exists_pole_window_cover_of_row_covers full p hpoint s A r hr k
    {w | ¬(closedLimitStrictPast Q full).HasLocalDimension w 4}
    (fun n => {z | P.rowCurvatureRadius n z ≤ τ}) (by
      intro w hw
      obtain ⟨y, he, hy, hs⟩ := P.exists_singular_row_points full (by rwa [hdim]) hreg w
        (by rw [hdim]; exact hw)
      exact ⟨y, he, hy, hs τ hτ⟩) hC
  exact ⟨C, hh', (show (C.card : ℝ) ≤ k by exact_mod_cast hcard).trans hk⟩

end ClosedNoncollapsedLimitPresentation

/-- A pair of geometric assertions on each given closed presentation
suffices at the frozen terminal-pole covering interface. -/
theorem closedTerminalPoleSingularCoverStatement_of_row_radius
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N]
    (hsource : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
      ∀ {h : ℝ} (hh : 0 ≤ h) (L : ℝ) (Q : MetricFlowPair.{u} (Iic h))
        (full : Q.times = Iic h), Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
        Q.flow.IsHConcentrated (bamlerHn 4) →
        ∀ P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q,
          P.RegularOfPositiveRowRadius full ∧ P.RowLowRadiusPowerCovers) :
    ClosedTerminalPoleSingularCoverStatement E N := by
  intro _ _ hdim h hh L Q full hfuture hpole hH hp p s A d hd
  obtain ⟨P⟩ := hp
  obtain ⟨hr, hc⟩ := hsource hdim hh L Q full hfuture hpole hH P
  exact P.singular_pole_covers_of_row_radius hdim full hpole hH p hr hc s A d hd

end RicciFlow.VolumeDichotomy
