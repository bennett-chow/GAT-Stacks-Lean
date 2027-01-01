import IndexTheory.Algebra.Normalization
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

/-!
# Canonical geometric quantities for the CGB targets

These definitions use the existing metric, Levi-Civita curvature, full tensor
inner product, and Riemannian measure. No curvature quantity is a free scalar
input, and no integral identity is assumed. The Pfaffian bridge is still open.
-/

namespace IndexTheory

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

abbrev Euclidean4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Full four-covariant Riemann tensor squared norm (no factor 1/4). -/
def riemannNormSq (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) : ℝ :=
  normSq0S g x 4 (metricRm04At g x)

/-- Squared norm of the canonical Ricci contraction. -/
def ricciNormSq (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) : ℝ :=
  normSq0S g x 2 (metricRicciAt g x)

/-- Canonical scalar integrand; equality with the Euler form is obligation ALG04. -/
def metricEulerDensity4 (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) : ℝ :=
  eulerDensity4 (riemannNormSq g x) (ricciNormSq g x) (metricScalarAt g x)

/-- Canonical Ricci-flatness predicate used by the downstream target. -/
def IsRicciFlat (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) : Prop :=
  ∀ x : M, metricRicciAt g x = 0

end
end IndexTheory
