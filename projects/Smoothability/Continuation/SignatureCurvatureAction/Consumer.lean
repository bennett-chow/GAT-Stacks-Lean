import Continuation.SignatureCurvatureAction.All
import Continuation.SignatureScalarCurvature.ScalarCoordinates

/-! Consumers for the original form action, all-rank contraction and normalization. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle IndexTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (R : Tensor13Section (I := I) (M := M)) (x : M)
    (A : Tensor0SSpace 0 I x) (X Y : TangentSpace I x) :
    curvatureAction0SAt R A X Y Fin.elim0 = 0 := by
  simp [curvatureAction0SAt]

example (x : M) (α : Tensor0SSpace 1 I x) (v : TangentSpace I x) :
    oneFormAtSlot0S α (fun _ => v) 0 = α := oneFormAtSlot0S_fin1_eq α _

example (g : SmoothRiemannianMetric I M) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : Tensor0SSpace 1 I x) :
    α = ∑ i, α (fun _ => b i) • dualToCotangent (tangentFlatLinear g x (b i)) := by
  have hInv : MetricInverseInBasis g x b (fun i j => if i = j then 1 else 0) := by
    intro i j
    constructor <;> simp [hON]
  simpa using oneForm_eq_sum_inv_flat g b _ hInv α

variable [T2Space M]

example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (s : ℕ) (A : Tensor0SSpace s I x)
    (X Y : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    letI : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
      ⟨hcov isOpen_univ⟩
    curvatureAction0SAt (CovariantDerivative.rm13Section cov hcov) A X Y slots =
      -∑ q, A (Function.update slots q (cov.curvatureTensor x X Y (slots q))) :=
  curvatureAction0SAt_rm13Section cov hcov A X Y slots

example (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) (x : M) :
    smoothTwoFormCurvaturePotential g α x = metricTwoFormCurvaturePotential g x (α x) :=
  smoothTwoFormCurvaturePotential_apply g α x

example (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M 2) (c : ℝ) :
    smoothTwoFormCurvaturePotential g (α + c • β) =
      smoothTwoFormCurvaturePotential g α + c • smoothTwoFormCurvaturePotential g β := by
  rw [map_add, map_smul]

example (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x
        (metricTwoFormCurvaturePotential g x (α x))) :=
  (smoothTwoFormCurvaturePotential g α).contMDiff

example (g : SmoothRiemannianMetric I M) (x : M) (u v w z : TangentSpace I x) :
    metricRm04 g x (vec4 u v w z) = metricRm04 g x (vec4 w z u v) :=
  (mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04_mem_algebraicCurvatureTensorSubmodule g x)).pair_swap u v w z

example (g : SmoothRiemannianMetric I M) (x : M) (u v w z : TangentSpace I x) :
    metricRm04 g x (vec4 u v w z) =
      metricRm13 g x (dualToCotangent (tangentFlatLinear g x z)) (vec3 u v w) :=
  metricRm04_lowers_metricRm13 g x u v w z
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
    let α := ContinuousAlternatingMap.elementaryCovector b.cDualBasis ![0,1]
    (∑ k, (curvatureAction0SAt (metricRm13 g) α.toContinuousMultilinearMap
      (b k) (b 0) ![b k,b 1] -
      curvatureAction0SAt (metricRm13 g) α.toContinuousMultilinearMap
        (b k) (b 1) ![b k,b 0])) = 4 * κ := by
  dsimp only
  rw [← metricTwoFormCurvaturePotential_apply_basis g x b hb]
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
