/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.Symmetry
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic
import RicciFlow.Geometry.Metric.FiniteIndependence

/-! Metric configuration predicates for the canonical intrinsic distance of a
smooth Riemannian metric. No unrelated metric on the manifold is an input. -/

noncomputable section
open Manifold Set
open scoped Manifold ContDiff NNReal

namespace CheegerJiangNaber
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Finite-scale cone symmetry uses the genuine complete intrinsic metric. -/
def IsSmoothQuantitativelySymmetric [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (k : ℕ) (ε : ℝ) (r : ℝ≥0) (x : M) : Prop :=
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : PseudoMetricSpace M := g.toPseudoMetricSpace
  letI : MetricSpace M := .ofT0PseudoMetricSpace M
  letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  Metric.IsQuantitativelySymmetric k ε r x

/-- Independence of a tuple measured in the canonical Riemannian distance. -/
def IsSmoothIndependentTupleInBall (g : SmoothRiemannianMetric I M)
    (k : ℕ) (α r R : ℝ) (x : M) (u : Fin (k + 1) → M) : Prop :=
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  letI : PseudoMetricSpace M := g.toPseudoMetricSpace
  letI : MetricSpace M := .ofT0PseudoMetricSpace M
  Metric.IsIndependentTupleInBall k α r R x u

/-- The canonical smooth symmetry predicate increases with tolerance. -/
theorem IsSmoothQuantitativelySymmetric.mono [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {hg : RiemannianMetricComplete g}
    {k : ℕ} {ε ε' : ℝ} {r : ℝ≥0} {x : M}
    (h : IsSmoothQuantitativelySymmetric g hg k ε r x) (hε : ε ≤ ε') :
    IsSmoothQuantitativelySymmetric g hg k ε' r x := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  exact Metric.IsQuantitativelySymmetric.mono h hε

end CheegerJiangNaber
