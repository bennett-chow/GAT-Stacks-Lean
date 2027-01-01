import Continuation.SignatureCurvaturePotential.All
import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm
import Continuation.SignatureScalarCurvature.RicciContraction
import Continuation.SignatureScalarCurvature.ScalarCoordinates
import Continuation.SignatureMetricHodge.MetricComparison

/-! Original-object, finite-regularity, degenerate-degree and normalization consumers. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle IndexTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example {s : ℕ} (g : SmoothRiemannianMetric I M)
    (A B : ∀ x : M, Tensor0SSpace s I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) 1
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (A x)))
    (hB : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) 1
      (fun x => TotalSpace.mk' (Tensor0SModel s ℝ E) x (B x))) :
    ContMDiff I 𝓘(ℝ) 1 (fun x => inner0S g x s (A x) (B x)) :=
  contMDiff_inner0S g A B hA hB

example (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => normSq0S g x 2
      (tensor0SFieldSmulByFun ∞ f hf (metricTensorField g) x)) :=
  contMDiff_normSq0S g _ (tensor0SFieldSmulByFun ∞ f hf (metricTensorField g)).contMDiff

example (x : M) (A : Tensor0SSpace 2 I x) : freezeFirstTwo0S A Fin.elim0 = A := by
  ext v
  have hv : v = vec2 (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hv, freezeFirstTwo0S_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

example (g : SmoothRiemannianMetric I M) (x : M) :
    normSq0S g x 0
      (Tensor0SField.fromScalarField (I := I) ∞ (fun _ : M => (3 : ℝ)) contMDiff_const x) = 9 := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  rw [normSq0S_eq_sum_sq_orthonormalBasis g x 0 b.toBasis hb]
  simp only [Tensor0SField.fromScalarField_apply]
  norm_num

example (g : SmoothRiemannianMetric I M) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (inferInstance : NormedAddCommGroup (TangentSpace I x)) =
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology :=
  (tangentMetricData_normedAddCommGroup_eq g x).symm

private noncomputable local instance (y : M) :
    FiniteDimensional ℝ (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) := by
  let : NormedAddCommGroup (TangentSpace I y) := tangentSpaceNormedAddCommGroup y
  let : NormedSpace ℝ (TangentSpace I y) := tangentSpaceNormedSpace y
  exact (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I y))).finiteDimensional_of_finite

variable [T2Space M]

example (g : SmoothRiemannianMetric I M) (x : M) :
    metricTwoFormCurvaturePotential g x = curvatureOperatorEndomorphismAt g x
      ⟨(-2 : ℝ) • metricRm04 g x -
        kulkarniNomizuField (metricRicci g) (metricTensorField g) x,
        metricTwoFormCurvaturePotentialTensor_mem g x⟩ := rfl

example (g : SmoothRiemannianMetric I M) :
    ContMDiff I
      (I.prod 𝓘(ℝ, (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk'
        ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)
        x (metricTwoFormCurvaturePotential g x)) :=
  (metricTwoFormCurvaturePotential g).contMDiff

example (g : SmoothRiemannianMetric I M) (x : M) :
    (twoFormMetricData g x).IsSymmetric (metricTwoFormCurvaturePotential g x).toLinearMap :=
  metricTwoFormCurvaturePotential_isSymmetric g x
end General

section Four
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x

example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (κ : ℝ)
    (hR : ∀ X Y Z W : TangentSpace 𝓘(ℝ, Euclidean4) x,
      metricRm04At g x (vec4 X Y Z W) =
        κ * (g.inner x Y Z * g.inner x W X - g.inner x X Z * g.inner x W Y)) :
    metricTwoFormCurvaturePotential g x
      (ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0,1]) ![b 0,b 1] = 4 * κ := by
  change curvatureOperatorEndomorphismAt g x
    ⟨metricTwoFormCurvaturePotentialTensor g x, metricTwoFormCurvaturePotentialTensor_mem g x⟩
    (ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0,1]) ![b 0,b 1] = _
  rw [curvatureOperatorEndomorphismAt_elementaryCovector_apply g x b hb]
  change -(((-2 : ℝ) • metricRm04 g x -
    kulkarniNomizuField (metricRicci g) (metricTensorField g) x) ![b 0,b 1,b 0,b 1]) = _
  rw [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, kulkarniNomizuField_apply]
  have hv (u v : TangentSpace 𝓘(ℝ, Euclidean4) x) : ![u,v] = vec2 u v := by
    funext i
    fin_cases i <;> rfl
  have h4 : ![b 0,b 1,b 0,b 1] = vec4 (b 0) (b 1) (b 0) (b 1) := by
    funext i
    fin_cases i <;> rfl
  simp only [metricRm04_apply, metricRicci_apply, metricTensorField_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h4, hR]
  simp only [hv]
  simp_rw [metricRicciAt_eq_sum_orthonormalBasis g x b hb, hR]
  norm_num [vec2, vec4, hb, Fin.sum_univ_succ]
  ring
end Four

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (x : Fin 0 → ℝ) : metricTwoFormCurvaturePotential g x = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousAlternatingMap.ext
  intro v
  exact (metricTwoFormCurvaturePotential g x a).map_eq_zero_of_eq v
    (show v 0 = v 1 from by
      funext i
      exact Fin.elim0 i) (by decide)
