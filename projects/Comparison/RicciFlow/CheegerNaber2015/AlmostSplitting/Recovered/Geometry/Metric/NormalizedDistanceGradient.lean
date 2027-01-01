/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Metric.RiemannianDistanceEikonal
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import DifferentialGeometry.Geometry.Operator.Laplacian.Basic

/-! Unit gradient for additively normalized actual distance away from its pole. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Additive normalization preserves the actual distance eikonal identity almost
everywhere away from the pole, including the nonsmooth cut-locus setting. -/
theorem ae_normalized_distance_gradient_unit
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) (c : ℝ) {U : Set M} (hU : U ⊆ {p}ᶜ) :
    ∀ᵐ x ∂(riemannianVolumeMeasure I M g).restrict U,
      normGradSqFun g (fun y => (riemannianEDistOf g p y).toReal - c) x = 1 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hlip : ∀ x y, edist ((riemannianEDistOf g p x).toReal)
      ((riemannianEDistOf g p y).toReal) ≤ (1 : ℝ≥0) * riemannianEDistOf g x y := by
    intro x y
    exact LipschitzWith.dist_right p x y
  have hdf := Analysis.Sobolev.Chart.ae_mdiff_of_lip g hlip
  have hunit := ae_restrict_of_ae_restrict_of_subset hU
    (ae_normGradSq_riemannian_distance_eq_one g hg p)
  filter_upwards [ae_restrict_of_ae hdf, hunit] with x hx hxunit
  have heq : gradFun g (fun y => (riemannianEDistOf g p y).toReal - c) x =
      gradFun g (fun y => (riemannianEDistOf g p y).toReal) x := by
    rw [gradFun_sub g hx (mdifferentiableAt_const (c := c)),
      Geometry.Operator.gradFun_const, sub_zero]
  rw [normGradSqFun_def, heq]
  exact hxunit
end DifferentialGeometry
