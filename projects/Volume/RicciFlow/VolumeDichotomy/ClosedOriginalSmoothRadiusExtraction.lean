/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedOriginalPositiveRadiusChartTail
import RicciFlow.VolumeDichotomy.ClosedOriginalIdentityAdmission
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence

/-! # Positive radius limsup produces smooth comparison on original rows -/

noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A positive lower radius bound on any selection of the original representatives
puts the limiting point in the smooth locus of that very selection. Only a
finite initial segment may need replacement to fit the open time domains. -/
theorem original_selected_smooth_of_positive_original_subsequence
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) (z : (P.originalOpenPairs none).flow.SpaceTime)
    (X : ∀ o, (P.poleRows o).flow.SpaceTime) (eq : X none = P.originalOpenPoint none z)
    (hx : P.comparison.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    (κ : ℕ → ℕ) (hκ : StrictMono κ) {l : ℝ} (hl : 0 < l)
    (hrad : ∀ᶠ k in atTop, ENNReal.ofReal l ≤ curvatureRadius
      (toSolutionOn (P.metric (κ k)) (closedPoleSlab (P.depth (κ k)) h hh))
      (X (some (κ k))).point.val (X (some (κ k))).time) :
    z ∈ P.originalSelectedSmoothLocus full hH κ := by
  have ht : ((X none).time : ℝ) < h := by rw [eq]; exact z.time.2.1
  obtain ⟨u, e₀, erows, hu⟩ := P.exists_original_strict_past_admitted_points_identity X hx ht
  have same : u none = z := by
    apply (Q.flow.restrictSpaceTimeEquiv inter_subset_right).injective
    exact Subtype.ext (e₀.trans eq)
  obtain ⟨ρ, α, hρ, hα, charts⟩ := P.exists_original_positive_radius_chart_bounds_on_tail
    full hH hpole u hu hl
  let v (o : Option ℕ) := u (o.map κ)
  have htop : ∃ s ∈ P.originalOpenTimes none, ((v none).time : ℝ) < s := by
    obtain ⟨s, hs, sh⟩ := exists_between (show ((v none).time : ℝ) < h from (u none).time.2.1)
    exact ⟨s, sh, hs⟩
  rw [← same]
  apply original_isSmoothAt_of_eventually_chart_bounds v (hu.comp_strictMono hκ) htop hρ hα
  filter_upwards [hκ.tendsto_atTop.eventually charts, hκ.tendsto_atTop.eventually erows, hrad]
    with k hc he hr
  apply hc
  let rad (y : (P.poleRows (some (κ k))).flow.SpaceTime) :=
    curvatureRadius (toSolutionOn (P.metric (κ k)) (closedPoleSlab (P.depth (κ k)) h hh))
      y.point.val y.time
  exact hr.trans_eq (congrArg rad he).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
