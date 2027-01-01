/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Metric.ExplicitPathLength
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls
import RicciFlow.VolumeDichotomy.ClosedDiracKernelMomentComparison
import RicciFlow.VolumeDichotomy.ClosedRebasedKernelCoordinates

/-! # The ordinary physical moment on the prescribed closed rows -/
noncomputable section
open Set MeasureTheory Filter TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped ENNReal Topology Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The physical Riemannian first moment at the actual earlier endpoint is exactly
the Dirac-to-kernel first moment of the closed row on its support, also at equal times. -/
theorem original_dirac_kernel_moment_eq_physical (i : ℕ)
    (s t : (P.poleRows (some i)).times) (st : s ≤ t)
    (x : (P.poleRows (some i)).flow.Slice t) (y : (P.poleRows (some i)).flow.Slice s) :
    (∫⁻ z, edist y z ∂(P.poleRows (some i)).flow.kernel s t st x) =
      ∫⁻ z, riemannianEDistOf (P.metric i s) y.val z
        ∂conjugateKernelMeasure (P.metric i) (P.originalKernel i) t x.val s := by
  have pushed := closedPoleHeatPair_map_transition hh (P.depth i) (P.metric i) (P.ricciFlow i)
    (P.pole i) s t st x
  let e (z : (P.poleRows (some i)).flow.Slice s) : N := z.val
  have hm : Measurable e := measurable_subtype_coe
  rw [← pushed]
  exact (lintegral_map (μ := (P.poleRows (some i)).flow.kernel s t st x)
    (continuous_riemannianEDistOf (P.metric i s) y.val).measurable hm).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
