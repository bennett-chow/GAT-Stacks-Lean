import Continuation.SignatureCurvatureOperator.All
import Continuation.SignatureTwoFormCoordinates.TwoFormCoordinates
import Continuation.SignatureMetricHodge.All

/-! Consumers for original curvature, normalization and native coordinates. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature IndexTheory
open scoped Manifold ContDiff RealInnerProductSpace BigOperators

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (x : M)

private noncomputable local instance (y : M) :
    FiniteDimensional ℝ (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) := by
  let : NormedAddCommGroup (TangentSpace I y) := tangentSpaceNormedAddCommGroup y
  let : NormedSpace ℝ (TangentSpace I y) := tangentSpaceNormedSpace y
  exact (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I y))).finiteDimensional_of_finite

example (a : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).flat.symm ((twoFormMetricData g x).flat a) = a :=
  (twoFormMetricData g x).flat.symm_apply_apply a

example (f : Module.Dual ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) :
    (twoFormMetricData g x).flat ((twoFormMetricData g x).flat.symm f) = f :=
  (twoFormMetricData g x).flat.apply_symm_apply f

example : curvatureOperatorEndomorphismAt g x 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  apply LinearMap.mem_ker.mp
  rw [curvatureOperatorEndomorphismAt_ker, curvatureOperatorKernelAt_zero]
  trivial

example (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    algebraicCurvatureTensorProjection g x (A : Tensor04At (I := I) x) = A :=
  algebraicCurvatureTensorProjection_coe g x A

example (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    (curvatureOperatorEndomorphismAt g x A).ker = curvatureOperatorKernelAt g x A :=
  curvatureOperatorEndomorphismAt_ker g x A

example [T2Space M] [BoundarylessManifold I M] :
    (metricAlgebraicCurvatureTensorAt g x : Tensor04At (I := I) x) = metricRm04At g x :=
  metricAlgebraicCurvatureTensorAt_coe g x

example :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm

end General

section Four
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
  (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
  (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)

example (a : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    twoFormCoordinates (curvatureOperatorEndomorphismAt g x
      (metricAlgebraicCurvatureTensorAt g x) a) b =
      Matrix.mulVec (CurvatureCoordinates4.matrix (MetricCurvature4.coefficients g x b))
        (twoFormCoordinates a b) :=
  MetricCurvature4.curvatureOperatorEndomorphismAt_coordinates g x b hb a

example :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let a := ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0,1]
    ∃ A : algebraicCurvatureTensorSubmodule (I := 𝓘(ℝ, Euclidean4)) (M := M) x,
      a ![b 0,b 1] = 1 ∧ curvatureOperatorEndomorphismAt g x A a ![b 0,b 1] = 1 := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, Euclidean4) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let a := ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0,1]
  let T : Tensor04At (I := 𝓘(ℝ, Euclidean4)) x :=
    -Tensor0SSpace.product (twoFormTensorAt a) (twoFormTensorAt a)
  have ha (v w : TangentSpace 𝓘(ℝ, Euclidean4) x) :
      a ![v,w] = b.cDualBasis 0 v * b.cDualBasis 1 w -
        b.cDualBasis 0 w * b.cDualBasis 1 v := by
    rw [ContinuousAlternatingMap.elementaryCovector_apply, Matrix.det_fin_two]
    rfl
  have hT (u v w z : TangentSpace 𝓘(ℝ, Euclidean4) x) :
      tensor04StandardAt T u v w z = -(a ![u,v] * a ![w,z]) := by
    change -Tensor0SSpace.product (twoFormTensorAt a) (twoFormTensorAt a) (vec4 u v w z) = _
    rw [Tensor0SSpace.product_apply]
    rfl
  have hA : T ∈ algebraicCurvatureTensorSubmodule (I := 𝓘(ℝ, Euclidean4)) x := by
    apply mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mpr
    refine ⟨?_,?_,?_⟩
    all_goals intro u v w z; simp only [hT,ha]; ring
  refine ⟨⟨T,hA⟩,?_,?_⟩
  · rw [ha]; simp
  · rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x b hb]
    have hv (u v w z : TangentSpace 𝓘(ℝ, Euclidean4) x) :
        T ![u,v,w,z] = -(a ![u,v] * a ![w,z]) := by
      have he : vec4 u v w z = ![u,v,w,z] := by
        ext q
        fin_cases q <;> rfl
      simpa only [tensor04StandardAt,he] using hT u v w z
    change (-1 / 2 : ℝ) * ∑ i, ∑ j, T ![b i,b j,b 0,b 1] * a ![b i,b j] = 1
    simp only [hv,ha,Module.Basis.cDualBasis_apply_self]
    norm_num [Fin.sum_univ_succ]
end Four
