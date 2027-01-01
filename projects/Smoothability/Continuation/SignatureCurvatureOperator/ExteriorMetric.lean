import Continuation.SignatureCurvatureOperator.Endomorphism
import Continuation.SignatureTensorMetrics.ExteriorComparison

/-! The original two-form metric and curvature symmetry in the canonical exterior metric. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff RealInnerProductSpace
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private noncomputable local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) := by
  let : NormedAddCommGroup (TangentSpace I x) := tangentSpaceNormedAddCommGroup x
  let : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x
  exact (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- The original two-form metric is twice the canonical exterior metric. -/
theorem twoFormMetricData_inner_eq_two_mul_inner (g : SmoothRiemannianMetric I M)
    (x : M) (a b : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (twoFormMetricData g x).inner a b =
      2 * ⟪(exteriorPower.musicalEquiv 2).symm a, (exteriorPower.musicalEquiv 2).symm b⟫ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact inner0S_two_alternating_eq_two_mul_inner g x a b

/-- The same original curvature operator is symmetric for the canonical exterior inner product. -/
theorem curvatureOperatorEndomorphismAt_inner_symm (g : SmoothRiemannianMetric I M)
    (x : M) (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (a b : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    ⟪(exteriorPower.musicalEquiv 2).symm (curvatureOperatorEndomorphismAt g x A a),
      (exteriorPower.musicalEquiv 2).symm b⟫ =
    ⟪(exteriorPower.musicalEquiv 2).symm a,
      (exteriorPower.musicalEquiv 2).symm (curvatureOperatorEndomorphismAt g x A b)⟫ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have h := curvatureOperatorEndomorphismAt_isSymmetric g x A a b
  change (twoFormMetricData g x).inner (curvatureOperatorEndomorphismAt g x A a) b =
    (twoFormMetricData g x).inner a (curvatureOperatorEndomorphismAt g x A b) at h
  rw [twoFormMetricData_inner_eq_two_mul_inner,
    twoFormMetricData_inner_eq_two_mul_inner] at h
  linarith

end DifferentialGeometry.Geometry.Curvature
