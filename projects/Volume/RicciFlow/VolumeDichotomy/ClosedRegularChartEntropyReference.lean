/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas

/-! # The earlier entropy reference at regular poles of the prescribed limit -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N]

/-- At every occupied four-dimensional regular chart pole of the prescribed ancient
limit, its actual transition kernel admits an earlier normalized potential mean
arbitrarily close to the Euclidean value from below. -/
def ClosedRegularChartEntropyReference : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)},
    Q.times = Iic h → Q.HasSingletonSlice h → Q.flow.IsHConcentrated (bamlerHn 4) →
    ∀ (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q),
      let F := (P.originalOpenPairs none).flow
      ∀ ε : ℝ, 0 < ε → ∀ (φ : F.RegularChart) (q : φ.Carrier) (t : φ.times),
        t.val ∈ φ.openTimes → φ.dim = 4 →
        let z := φ.toSpaceTime (q, t)
        ∃ s : (P.originalOpenPairs none).times, ∃ hst : s < z.time,
          -ε / 2 ≤ (∫ y, -Real.log (F.regularPartHeatKernel z ⟨s, y⟩) -
            2 * Real.log (4 * Real.pi * ((z.time : ℝ) - s)) ∂F.kernel s z.time hst.le z.point) - 2

end RicciFlow.VolumeDichotomy
