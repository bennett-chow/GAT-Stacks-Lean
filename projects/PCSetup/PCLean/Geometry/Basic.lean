import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Riemannian geometry preliminaries

Metrics, curvature, and the geometric quantities that appear in the
Ricci flow argument. Mathlib does not yet contain a full Riemannian
geometry library, so several notions are introduced here as structures
whose axioms will be discharged later.
-/

namespace PCLean

/-- A Riemannian metric on a smooth manifold `M`, given as a smoothly
varying family of inner products on the tangent spaces.

TODO: replace by Mathlib's `IsRiemannianManifold`
(`Mathlib.Geometry.Manifold.Riemannian.Basic`). -/
structure RiemannianMetric (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] where
  /-- Placeholder for the metric tensor. -/
  tensor : Unit

/-- Scalar curvature of a metric, as a real-valued function on `M`. -/
noncomputable def scalarCurvature {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (_g : RiemannianMetric M) : M → ℝ :=
  fun _ => 0 -- TODO

/-- Volume of a compact Riemannian 3-manifold. -/
noncomputable def volume {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (_g : RiemannianMetric M) : ℝ :=
  0 -- TODO

end PCLean
