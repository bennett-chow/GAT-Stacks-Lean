import IndexTheory.Geometry.MetricCurvatureCoordinates4
import IndexTheory.Geometry.CurvatureForms
import IndexTheory.Algebra.WedgeCoordinates4

/-!
# The four-dimensional Pfaffian formed from actual curvature two-forms

The frame-indexed form is constructed by exterior multiplication. Its value
on the same orthonormal frame is the geometric Euler polynomial divided by 8.
-/

namespace IndexTheory.MetricCurvature4

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open CurvatureCoordinates4 ContinuousAlternatingMap

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The Pfaffian of the Levi–Civita curvature matrix in a specified four-frame. -/
def framePfaffianAt (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (e : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 4]→L[ℝ] ℝ :=
  wedgeProduct (curvatureTwoFormAt g x (e 0) (e 1))
      (curvatureTwoFormAt g x (e 2) (e 3)) (ContinuousLinearMap.mul ℝ ℝ) -
    wedgeProduct (curvatureTwoFormAt g x (e 0) (e 2))
      (curvatureTwoFormAt g x (e 1) (e 3)) (ContinuousLinearMap.mul ℝ ℝ) +
    wedgeProduct (curvatureTwoFormAt g x (e 0) (e 3))
      (curvatureTwoFormAt g x (e 1) (e 2)) (ContinuousLinearMap.mul ℝ ℝ)

theorem curvatureTwoFormAt_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (e : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) (p : Fin 6) :
    twoFormCoordinates (curvatureTwoFormAt g x (e (pairLeft p)) (e (pairRight p))) e =
      matrix (coefficients g x e) p := by
  funext q
  rw [twoFormCoordinates, curvatureTwoFormAt_apply]
  change frameTensor g x e (pairLeft p) (pairRight p) (pairLeft q) (pairRight q) = _
  rw [← tensor_coefficients, tensor_pair]

theorem framePfaffianAt_apply
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (e : Fin 4 → TangentSpace 𝓘(ℝ, Euclidean4) x) :
    framePfaffianAt g x e e = pfaffianCoefficient (coefficients g x e) := by
  unfold framePfaffianAt pfaffianCoefficient
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ← wedgeTop_twoFormCoordinates]
  have h0 := curvatureTwoFormAt_coordinates g x e 0
  have h1 := curvatureTwoFormAt_coordinates g x e 1
  have h2 := curvatureTwoFormAt_coordinates g x e 2
  have h3 := curvatureTwoFormAt_coordinates g x e 3
  have h4 := curvatureTwoFormAt_coordinates g x e 4
  have h5 := curvatureTwoFormAt_coordinates g x e 5
  change twoFormCoordinates (curvatureTwoFormAt g x (e 0) (e 1)) e = _ at h0
  change twoFormCoordinates (curvatureTwoFormAt g x (e 0) (e 2)) e = _ at h1
  change twoFormCoordinates (curvatureTwoFormAt g x (e 0) (e 3)) e = _ at h2
  change twoFormCoordinates (curvatureTwoFormAt g x (e 1) (e 2)) e = _ at h3
  change twoFormCoordinates (curvatureTwoFormAt g x (e 1) (e 3)) e = _ at h4
  change twoFormCoordinates (curvatureTwoFormAt g x (e 2) (e 3)) e = _ at h5
  rw [h0, h1, h2, h3, h4, h5]

theorem framePfaffianAt_eq_metricEulerPolynomial
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    8 * framePfaffianAt g x e e =
      eulerPolynomial4 (IndexTheory.riemannNormSq g x)
        (IndexTheory.ricciNormSq g x)
        (DifferentialGeometry.Geometry.Curvature.metricScalarAt g x) := by
  rw [framePfaffianAt_apply]
  exact pfaffianCoefficient_eq_metricEulerPolynomial g x e hON

end
end IndexTheory.MetricCurvature4
