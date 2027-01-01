import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection
import IndexTheory.Algebra.Normalization
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

/-!
# Canonical geometric quantities for the CGB targets

These definitions use the existing metric, Levi-Civita curvature, full tensor
inner product, and Riemannian measure. No curvature quantity is a free scalar
input, and no integral identity is assumed. The Pfaffian bridge is proved in `Geometry.EulerForm4`.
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


namespace IndexTheory

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

theorem riemannNormSq_contMDiff
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) :
    ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ) ∞ (riemannNormSq g) := by
  exact DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g (metricRm04 g)

theorem ricciNormSq_contMDiff
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) :
    ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ) ∞ (ricciNormSq g) := by
  exact DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g (metricRicci g)

theorem metricEulerDensity4_contMDiff
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) :
    ContMDiff 𝓘(ℝ, Euclidean4) 𝓘(ℝ) ∞ (metricEulerDensity4 g) := by
  exact (((riemannNormSq_contMDiff g).sub
    (contMDiff_const.mul (ricciNormSq_contMDiff g))).add
      ((metricScalar_smooth g).pow 2)).div_const (32 * Real.pi ^ 2)

end IndexTheory


namespace IndexTheory
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M]

theorem metricEulerDensity4_eq_riemannNormSq_of_ricci_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (hRic : metricRicciAt g x = 0) :
    metricEulerDensity4 g x = riemannNormSq g x / (32 * Real.pi ^ 2) := by
  simp [metricEulerDensity4, ricciNormSq, metricScalarAt, hRic,
    normSq0S, inner0S, metricTracePair0SAt, eulerDensity4, eulerPolynomial4]

end
end IndexTheory
