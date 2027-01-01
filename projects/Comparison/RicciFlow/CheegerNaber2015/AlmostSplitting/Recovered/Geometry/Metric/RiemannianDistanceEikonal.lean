/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.DistanceEikonal
import DifferentialGeometry.Analysis.Sobolev.Manifold.Lipschitz
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Geodesic.Ray
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! The actual complete Riemannian distance satisfies the eikonal equation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- At every differentiability point away from its center, the actual complete
Riemannian distance has squared gradient norm one. All metric compatibility
data are derived from the given smooth metric. -/
theorem normGradSq_riemannian_distance_eq_one
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (q x : M) (hqx : q ≠ x)
    (hdf : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => (riemannianEDistOf g q y).toReal) x) :
    normGradSqFun g (fun y => (riemannianEDistOf g q y).toReal) x = 1 := by
  have hn : Module.finrank ℝ E ≠ 0 := by
    intro hz
    let : Subsingleton M := subsingleton_of_preconnected_of_finrank_eq_zero I hz
    exact hqx (Subsingleton.elim q x)
  let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
  let : ConnectedSpace M := { toNonempty := ⟨q⟩ }
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun y z => riemannianEDistOf_ne_top g y z)
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  exact Geometry.Topology.gradient_dist_normSq_eq_one g hEnorm q x hqx hdf

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The distance from a point has unit gradient almost everywhere off the
center, for the actual Riemannian volume. This includes zero-dimensional
manifolds, where the complement of the center is empty. -/
theorem ae_normGradSq_riemannian_distance_eq_one
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (q : M) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict ({q}ᶜ),
      normGradSqFun g (fun y => (riemannianEDistOf g q y).toReal) x = 1 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hlip : ∀ x y, edist ((riemannianEDistOf g q x).toReal)
      ((riemannianEDistOf g q y).toReal) ≤ (1 : ℝ≥0) * riemannianEDistOf g x y := by
    intro x y
    exact LipschitzWith.dist_right q x y
  have hdf := Analysis.Sobolev.Chart.ae_mdiff_of_lip g hlip
  filter_upwards [ae_restrict_of_ae hdf, ae_restrict_mem (measurableSet_singleton q).compl]
    with x hx hne
  exact normGradSq_riemannian_distance_eq_one g hg q x
    (by simpa only [mem_compl_iff, mem_singleton_iff, ne_eq, eq_comm] using hne) hx
end DifferentialGeometry
