/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.Geometry.Metric.PointedRescaling

/-!+# The actual manifold-sequence hypotheses of CJN

The input is a sequence of complete connected smooth Riemannian manifolds,
with their intrinsic distances, Riemannian volumes and Ricci tensors. No
rectifiability, packing, cone, or harmonic-map conclusion is included as input.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Integral.Measure MeasureTheory
open scoped Manifold ContDiff
universe u

namespace CheegerJiangNaber

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

/-- The normalized lower-Ricci, completeness and noncollapse assumptions on one
member of the approximating sequence. The unit-ball measure is the actual
Riemannian volume, and the Ricci bound is one-sided. -/
def IsNormalizedNoncollapsed {n : ℕ}
    (P : PointedRiemannianManifold.{u, 0, 0} (𝓡 n)) (v : ℝ) : Prop :=
  letI : TopologicalSpace.MetrizableSpace P.M := Manifold.metrizableSpace (𝓡 n) P.M
  letI : MeasurableSpace P.M := borel P.M
  letI : BorelSpace P.M := ⟨rfl⟩
  ConnectedSpace P.M ∧ RiemannianMetricComplete P.metric ∧
    RicciBoundedBelow P.metric (-((n - 1 : ℕ) : ℝ)) ∧
    v ≤ (riemannianVolumeMeasure (𝓡 n) P.M P.metric).real
      (riemannianBallOf P.metric P.basepoint 1)

/-- A concrete smooth presentation of a noncollapsed Ricci limit. The target
metric is supplied by the caller; convergence uses the canonical intrinsic
Riemannian metric on every source manifold. -/
structure NoncollapsedRicciLimitPresentation (n : ℕ) (v : ℝ)
    (X : Type u) [MetricSpace X] (p : X) where
  manifolds : ℕ → PointedRiemannianManifold.{u, 0, 0} (𝓡 n)
  normalized : ∀ i, IsNormalizedNoncollapsed (manifolds i) v
  convergence :
    letI : ∀ i, ConnectedSpace (manifolds i).M := fun i => (normalized i).1
    letI : ∀ i, TopologicalSpace.MetrizableSpace (manifolds i).M :=
      fun i => Manifold.metrizableSpace (𝓡 n) (manifolds i).M
    letI : ∀ i, PseudoMetricSpace (manifolds i).M :=
      fun i => (manifolds i).metric.toPseudoMetricSpace
    Metric.TendstoPointedGromovHausdorff (fun i => (manifolds i).M)
      (fun i => (manifolds i).basepoint) p

/-- Existence of an actual noncollapsed smooth Ricci-limit presentation. -/
def IsNoncollapsedRicciLimit (n : ℕ) (v : ℝ) {X : Type u} [MetricSpace X] (p : X) : Prop :=
  Nonempty (NoncollapsedRicciLimitPresentation n v X p)

end CheegerJiangNaber
