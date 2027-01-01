/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.RiemannianHausdorffVolume
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import Mathlib.Geometry.Manifold.Metrizable

/-! The exact measure identity on the canonical metric used by the CJN necks. -/

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Metric
open DifferentialGeometry Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The project's existing normalized Hausdorff measure equals actual
Riemannian volume on the canonical intrinsic metric. No comparison constant,
Ricci bound, noncollapse hypothesis or separate measure witness is supplied. -/
theorem canonical_normalizedHausdorffMeasure_eq_riemannianVolumeMeasure
    (g : SmoothRiemannianMetric I M) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    normalizedHausdorffMeasure (Module.finrank ℝ E) M = riemannianVolumeMeasure I M g := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  let : IsRiemannianManifold I M := ⟨fun x y => by
    change riemannianEDistOf g x y = riemannianEDist I x y
    exact riemannianEDistOf_eq_riemannianEDist g hEnorm x y⟩
  exact normalizedHausdorffEMeasure_eq_riemannianVolumeMeasure g hEnorm

end DifferentialGeometry.Geometry.Metric
