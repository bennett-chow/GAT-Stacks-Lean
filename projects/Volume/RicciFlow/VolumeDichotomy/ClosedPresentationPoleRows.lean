/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes

/-! # Approximating points by the original closed pole rows -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The original source rows and the fixed limit of this presentation. -/
abbrev poleRows := varyingFamily (fun n => closedPoleHeatPair hh (P.depth n)
  (P.metric n) (P.ricciFlow n) (P.pole n)) Q

theorem rowGreatest (n : ℕ) : IsGreatest (P.poleRows (some n)).times h := by
  exact isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) (P.depth n); linarith)

/-- Compact closed heat-kernel bounds on exactly the rows defining the
comparison. In particular, at the terminal time only the pole lies in support. -/
theorem row_concentrated_singleton (n : ℕ) :
    (P.poleRows (some n)).flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) ∧
      (P.poleRows (some n)).HasSingletonSlice h := by
  have htop := P.rowGreatest n
  have hb := superRicciFlowHeatKernelPair_compactnessBounds_of_locallySmooth
    ordConnected_Icc (P.ricciFlow n).locallySmooth ((P.ricciFlow n).isSuperRicciFlowOn.mono
      interior_subset) htop (P.pole n) (singleton_subset_iff.mpr htop.1)
    zero_le_one (fun _ _ => le_rfl)
  exact ⟨hb.1.concentrated, hb.2⟩

/-- Every point has representatives on the prescribed comparison whose
source times eventually equal its time. No subsequence selection is needed. -/
theorem exists_row_point_at_same_time
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) (z : Q.flow.SpaceTime) :
    ∃ x : ∀ o, (P.poleRows o).flow.SpaceTime, x none = z ∧
      P.comparison.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ ∧
      ∀ᶠ n in atTop, ((x (some n)).time : ℝ) = z.time := by
  apply P.converges.exists_pointConvergesWithin_of_full_times ordConnected_Iic
    (fun _ => Subset.rfl) (fun n => ⟨h, (P.rowGreatest n).1⟩) (H := bamlerHn (Module.finrank ℝ E))
  rintro (_ | n)
  · exact hH
  · exact (P.row_concentrated_singleton n).1

/-- The original terminal support point on a source row. Singleton support
makes this independent of the choice of a nonempty-slice witness. -/
def terminalRow (n : ℕ) : (P.poleRows (some n)).flow.SpaceTime :=
  ⟨⟨h, (P.rowGreatest n).1⟩, Classical.choice ((P.poleRows (some n)).nonempty_slice _)⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
