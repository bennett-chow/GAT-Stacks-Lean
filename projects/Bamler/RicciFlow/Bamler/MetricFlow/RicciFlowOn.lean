/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowTransport
import RicciFlow.Bamler.MetricFlow.SmoothFlowIntrinsic
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.EvolvingLocallySmooth

/-! # The original metric flow from an actual Ricci flow on its time carrier

The existing smooth metric-flow construction is used with analytic slab inputs
derived from the actual Ricci equation and local coefficient extensions. Its
original metrics and kernel are retained, including admitted endpoint rows.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff
namespace Bamler.SmoothFlow
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {J : Set ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original full metric flow. Only actual interval Ricci data and the
original full heat kernel are supplied; all analytic constructor inputs are derived. -/
def metricFlowOfRicciFlowOn (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) : MetricFlow.{u} J :=
  evolvingMetricFlowOfSuperRicciFlowOn hJ
    (fun c hc d hd hcd =>
      (metricFamilyLocallySmoothOn_of_locallySmoothOn (a := c) (b := d) hflow.metric_local_extension
        (hJ.out hc hd)).metricFamilySmoothOn hcd)
    (forall_isEvolvingHeatKernel_of_lt fun c hc d hd hcd => hK c d hcd (hJ.out hc hd))
    (isSuperRicciFlowOn_of_hasDerivWithinAt_eq fun t ht x v =>
      (hflow.equation t (interior_subset ht) x v v).mono interior_subset)

/-- The full original slice keeps its Riemannian distance at every admitted time. -/
theorem metricFlowOfRicciFlowOn_edist (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) (t : J) (x y : M) :
    edist (α := (metricFlowOfRicciFlowOn hJ hflow hK).Slice t) x y =
      riemannianEDistOf (g t) x y := rfl

/-- The exact original conjugate measure is the metric-flow row, also at equal times. -/
theorem metricFlowOfRicciFlowOn_kernel (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) {s t : J} (hst : s ≤ t) (p : M) :
    (metricFlowOfRicciFlowOn hJ hflow hK).kernel s t hst p =
      conjugateKernelMeasure g K t p s :=
  evolvingMetricFlowOfSuperRicciFlowOn_kernel_eq_conjugateKernelMeasure hJ _ _ _ hst p

/-- Intrinsicness of the original Ricci flow follows for its actual full slices. -/
theorem isIntrinsic_metricFlowOfRicciFlowOn (hJ : OrdConnected J)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) :
    (metricFlowOfRicciFlowOn hJ hflow hK).IsIntrinsic :=
  isIntrinsic_evolvingMetricFlowOfSuperRicciFlowOn hJ _ _ _

end Bamler.SmoothFlow
