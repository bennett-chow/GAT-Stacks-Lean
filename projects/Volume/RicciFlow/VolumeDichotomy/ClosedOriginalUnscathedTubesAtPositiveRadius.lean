/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPositiveRadiusChartTail
import RicciFlow.VolumeDichotomy.ClosedOriginalSubsequenceSmoothLocus
import RicciFlow.VolumeDichotomy.ClosedRadiusPoleCovers
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses
import RicciFlow.Bamler.Spacetime.OpenParabolic

/-! # The source neighborhoods in the parabolic convergence theorem at positive radius -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Positive physical curvature radii along the prescribed strict-past representatives
give the open unscathed neighborhoods, spacetime curvature bound and actual ball volume
required by Bamler II, Theorem 9.24, with constants fixed before the late index. -/
theorem original_positive_radius_gives_open_unscathed_tubes
    (full : Q.times = Iic h) (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice h) (X : ∀ o, (P.originalOpenPairs o).flow.SpaceTime)
    (conv : P.originalOpenComparison.PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅) {l : ℝ} (pos : 0 < l)
    (radius : ∀ᶠ i in atTop, ENNReal.ofReal l ≤ P.rowCurvatureRadius i
      (P.originalOpenPoint (some i) (X (some i)))) :
    let A := P.original_strict_past_setting full conc
    let I := A.ordConnected_times
    let N := P.originalOpenPairs_nontrivial full
    let C := A.regularPartsCompatible'
    ∃ r α : ℝ, 0 < r ∧ 0 < α ∧ ∀ᶠ i in atTop,
      ∃ reg : X (some i) ∈ (P.originalOpenPairs (some i)).flow.regularPart,
        let S := regularSpacetime I N C (some i)
        let p := (⟨X (some i),reg⟩ : (P.originalOpenPairs (some i)).flow.regularPart)
        S.IsOpenUnscathed p r (r ^ 2) (r ^ 2) ∧
        S.RmBoundedOn (S.openParabolicNbhd p r (r ^ 2) (r ^ 2)) (r ^ 2)⁻¹ ∧
        ENNReal.ofReal α ≤ regularBallVolume I N C (some i) (X (some i)) r := by
  intro A I N C
  obtain ⟨ρ,α,rp,ap,charts⟩ := P.exists_original_positive_radius_chart_bounds_on_tail
    full conc pole X conv pos
  refine ⟨ρ / 2,α,half_pos rp,ap,?_⟩
  filter_upwards [charts,radius] with i chart high
  obtain ⟨φ,y,ht,hit,bounds,band⟩ := chart high
  obtain ⟨reg,⟨_,safe⟩,⟨_,curv⟩,vol⟩ := regularClauses_of_bounds I N C φ y ht rp bounds band
  rw [← hit]
  exact ⟨reg,safe.isOpenUnscathed,
    curv.mono (fun _ hz => hz.1),vol⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
