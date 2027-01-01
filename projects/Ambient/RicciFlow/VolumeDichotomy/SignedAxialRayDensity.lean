/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGaussianTesting

/-! # The exact signed-ray density and its geometric error -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Moving the negative axial Ricci term to the right gives this signed-ray
residual. The derivative of the test is contracted with the invariant flux. -/
def axialRayDensity (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (b ψ : M → ℝ) (T : ℝ) (x : M) : ℝ :=
  (ψ x * (b x + LinearMap.trace ℝ (TangentSpace I x)
    ((metricCov g (fun y => n y) x).toLinearMap *
      (metricCov g (fun y => n y) x).toLinearMap) - (axialDivergence g n x) ^ 2) +
    g.inner x (gradFun g ψ x) (axialYanoFlux g n x)) * gaussianWeight (f : M → ℝ) T x

/-- The exact error consists of the normal sectional correction Ric(n,n)−b
and the Gaussian drift of the same invariant axial flux. -/
def axialRayError (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (b ψ : M → ℝ) (T : ℝ) (x : M) : ℝ :=
  ψ x * (b x - ricciTensor g x (n x) (n x) +
    T⁻¹ * g.inner x (gradFun g f x) (axialYanoFlux g n x)) *
      gaussianWeight (f : M → ℝ) T x

/-- The compact signed-ray residual equals its actual geometric error,
without an assumed axial integration-by-parts formula. -/
theorem integral_axialRayDensity_eq_error [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (f ψ : C^∞⟮I, M; ℝ⟯)
    (n : SmoothTangentField (I := I) (M := M)) (b : M → ℝ) (T : ℝ)
    (hψ : HasCompactSupport (ψ : M → ℝ))
    (he : Integrable (axialRayError g f n b ψ T)
      (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Integrable (axialRayDensity g f n b ψ T) (riemannianVolumeMeasure (I := I) (M := M) g) ∧
    (∫ x, axialRayDensity g f n b ψ T x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, axialRayError g f n b ψ T x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hw := integral_compact_axial_yano_density g f ψ n T hψ
  let D := fun x => axialRayDensity g f n b ψ T x - axialRayError g f n b ψ T x
  let W := fun x => (ψ x * (ricciTensor g x (n x) (n x) +
    LinearMap.trace ℝ (TangentSpace I x)
      ((metricCov g (fun y => n y) x).toLinearMap *
        (metricCov g (fun y => n y) x).toLinearMap) -
    (axialDivergence g n x) ^ 2 -
    T⁻¹ * g.inner x (gradFun g f x) (axialYanoFlux g n x)) +
      g.inner x (gradFun g ψ x) (axialYanoFlux g n x)) * gaussianWeight (f : M → ℝ) T x
  have heq : D = W := by
    funext x
    dsimp only [D, W, axialRayDensity, axialRayError]
    ring
  have hD : Integrable D (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, D x ∂(riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
    rw [heq]
    exact hw
  have hr : axialRayDensity g f n b ψ T = (fun x => D x + axialRayError g f n b ψ T x) := by
    funext x
    dsimp only [D]
    ring
  rw [hr]
  exact ⟨hD.1.add he, by rw [integral_add hD.1 he, hD.2, zero_add]⟩

end RicciFlow.VolumeDichotomy
