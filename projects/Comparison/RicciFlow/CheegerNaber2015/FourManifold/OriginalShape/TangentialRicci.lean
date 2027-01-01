/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.PrincipalFrame
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

/-! Tangential trace of the ambient curvature of a spherical quotient hypersurface. -/
noncomputable section
open Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Curvature Geometry.Riemannian
  Tensor0SBundle Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] {Q : RoundSphereQuotient V₄ 3}

/-- Coordinates of an angular tangent vector in an induced orthonormal frame. -/
theorem angular_repr_of_orthonormal (h : SmoothRiemannianMetric (𝓡 3) Q.Q) (z : Q.Q)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) z))
    (hb : ∀ i j, h.inner z (b i) (b j) = if i = j then 1 else 0)
    (v : TangentSpace (𝓡 3) z) (i : Fin 3) : b.repr v i = h.inner z v (b i) := by
  classical
  symm
  calc
    _ = h.inner z (b i) (∑ k, b.repr v k • b k) := by rw [b.sum_repr,h.symm]
    _ = ∑ k, b.repr v k * h.inner z (b i) (b k) := by simp only [map_sum,map_smul,smul_eq_mul]
    _ = _ := by simp [hb]

/-- Project the ambient curvature into the angular tangent space with the metric adjoint
of the differential. Tracing this endomorphism sums only over tangent directions. -/
def angularCurvatureEnd (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (g : SmoothRiemannianMetric (𝓡 4) M) (j : Q.Q → M) (z : Q.Q)
    (v w : TangentSpace (𝓡 3) z) : Module.End ℝ (TangentSpace (𝓡 3) z) :=
  let L := mfderiv (𝓡 3) (𝓡 4) j z
  let P := MetricFiberData.adjoint (tangentMetricData h z).metric
    (tangentMetricData g (j z)).metric L.toLinearMap
  let R := riemannOp (LeviCivita g) (j z)
  P.comp (((R.flip (L v)).flip (L w)).toLinearMap.comp L.toLinearMap)

theorem inner_angularCurvatureEnd (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (g : SmoothRiemannianMetric (𝓡 4) M) (j : Q.Q → M) (z : Q.Q)
    (v w a b : TangentSpace (𝓡 3) z) :
    let L := mfderiv (𝓡 3) (𝓡 4) j z
    h.inner z (angularCurvatureEnd h g j z v w a) b =
      metricRm04StandardAt g (j z) (L a) (L v) (L w) (L b) := by
  let L := mfderiv (𝓡 3) (𝓡 4) j z
  change h.inner z _ b = metricRm04StandardAt g (j z) (L a) (L v) (L w) (L b)
  rw [DifferentialGeometry.CheegerGromovCompactness.metricRm04StandardAt_eq_inner_riemannOp,
    g.symm]
  exact MetricFiberData.adjoint_inner (tangentMetricData h z).metric
    (tangentMetricData g (j z)).metric L.toLinearMap _ b

/-- The restriction of ambient Ricci contraction to three angular directions. -/
def angularRicciForm (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (g : SmoothRiemannianMetric (𝓡 4) M) (j : Q.Q → M) (z : Q.Q) :
    LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) z) :=
  LinearMap.mk₂ ℝ (fun v w => LinearMap.trace ℝ _ (angularCurvatureEnd h g j z v w))
    (fun v v' w => by
      rw [← map_add]; congr 1; ext a
      simp [angularCurvatureEnd])
    (fun c v w => by
      rw [← LinearMap.map_smul]; congr 1; ext a
      simp [angularCurvatureEnd])
    (fun v w w' => by
      rw [← map_add]; congr 1; ext a
      simp [angularCurvatureEnd])
    (fun c v w => by
      rw [← LinearMap.map_smul]; congr 1; ext a
      simp [angularCurvatureEnd])

theorem angularRicciForm_eq_sum (h : SmoothRiemannianMetric (𝓡 3) Q.Q)
    (g : SmoothRiemannianMetric (𝓡 4) M) (j : Q.Q → M) (z : Q.Q)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) z))
    (hb : ∀ i k, h.inner z (b i) (b k) = if i = k then 1 else 0)
    (v w : TangentSpace (𝓡 3) z) :
    let L := mfderiv (𝓡 3) (𝓡 4) j z
    angularRicciForm h g j z v w = ∑ i, metricRm04StandardAt g (j z) (L (b i)) (L v)
      (L w) (L (b i)) := by
  change LinearMap.trace ℝ _ _ = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  change ∑ i, (LinearMap.toMatrix b b (angularCurvatureEnd h g j z v w)) i i = _
  simp_rw [LinearMap.toMatrix_apply,angular_repr_of_orthonormal h z b hb,
    inner_angularCurvatureEnd h g j z]

end DifferentialGeometry.FourManifold
