/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ExteriorImage
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Kernel

/-! In dimension three, parallel transport of the actual rank-one null line
forces parallel transport of the full curvature kernel. No orientation is chosen. -/
noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A line of two-forms in dimension three is uniquely determined by its
contraction-annihilator line; the auxiliary inner product is the actual metric. -/
theorem twoForm_line_eq_of_contractionAnnihilator_eq
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) (x : M)
    (K J : Submodule ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))
    (hK : Module.finrank ℝ K = 1) (hJ : Module.finrank ℝ J = 1)
    (hAnn : ContinuousAlternatingMap.contractionAnnihilator K =
      ContinuousAlternatingMap.contractionAnnihilator J) : K = J := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : NormedAddCommGroup (TangentSpace I x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      x
  let : InnerProductSpace ℝ (TangentSpace I x) := Bundle.instInnerProductSpaceReal x
  have h₁ :=
    ContinuousAlternatingMap.eq_musicalEquiv_map_orthogonal_contractionAnnihilator_of_finrank_eq_one
    hdim K hK
  have h₂ :=
    ContinuousAlternatingMap.eq_musicalEquiv_map_orthogonal_contractionAnnihilator_of_finrank_eq_one
    hdim J hJ
  have hAnn' : ContinuousAlternatingMap.contractionAnnihilator K =
      ContinuousAlternatingMap.contractionAnnihilator J := by
    simpa only [ContinuousAlternatingMap.contractionAnnihilator] using hAnn
  rw [h₁,h₂,hAnn']

private theorem ker_eq_metric_orthogonal_range
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : MetricFiberData V) (A : V →ₗ[ℝ] V) (hA : D.IsSymmetric A) :
    A.ker = D.orthogonal A.range := by
  ext v
  rw [LinearMap.mem_ker,MetricFiberData.mem_orthogonal]
  constructor
  · intro hv w hw
    obtain ⟨u,rfl⟩ := hw
    rw [hA,hv]
    simp only [MetricFiberData.inner_apply,map_zero]
  · intro hv
    apply (D.inner_self_eq_zero_iff (A v)).mp
    rw [← hA]
    exact hv _ ⟨A v,rfl⟩

/-- Parallel transport of the actual rank-one image-annihilator determines
parallel transport of the actual two-form curvature image. -/
theorem curvatureOperatorImage_parallel_of_nullLine_parallel
    [I.Boundaryless] [T2Space M]
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hrank : ∀ x, Module.finrank ℝ (curvatureOperatorImageAt g x ⟨A x, hA x⟩) = 1)
    (hL : IsParallelSubmoduleFamily g
      (fun x => curvatureOperatorImageAnnihilatorAt g x ⟨A x, hA x⟩)) :
    IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorImageAt g x ⟨A x, hA x⟩) := by
  let : ∀ x : M, FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) := fun x =>
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  intro γ hγ a b hab
  let e := (Riemannian.Variation.parallelTransportLinearEquivBetween
    g γ hγ hab).toContinuousLinearEquiv
  let F := e.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := ℝ)
  let K := curvatureOperatorImageAt g (γ a) ⟨A (γ a), hA (γ a)⟩
  let J := curvatureOperatorImageAt g (γ b) ⟨A (γ b), hA (γ b)⟩
  have hmaprank : Module.finrank ℝ (Submodule.map F.toLinearMap K) = 1 :=
    (F.toLinearEquiv.finrank_map_eq K).trans (hrank (γ a))
  have hAnn := ContinuousAlternatingMap.map_contractionAnnihilator_of_map_eq
    K (Submodule.map F.toLinearMap K) e rfl
  exact twoForm_line_eq_of_contractionAnnihilator_eq hdim g (γ b)
    _ J hmaprank (hrank (γ b)) (hAnn.symm.trans (hL γ hγ hab))

/-- The full alternating curvature kernel is parallel whenever its actual
rank-one tangent null line is parallel. -/
theorem curvatureOperatorKernel_parallel_of_nullLine_parallel
    [I.Boundaryless] [T2Space M]
    (hdim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 4)
    (hA : ∀ x, A x ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hrank : ∀ x, Module.finrank ℝ (curvatureOperatorImageAt g x ⟨A x, hA x⟩) = 1)
    (hL : IsParallelSubmoduleFamily g
      (fun x => curvatureOperatorImageAnnihilatorAt g x ⟨A x, hA x⟩)) :
    IsParallelContinuousAlternatingSubmoduleFamily g
      (fun x => curvatureOperatorKernelAt g x ⟨A x, hA x⟩) := by
  let : ∀ x : M, FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) := fun x =>
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  have hImage := curvatureOperatorImage_parallel_of_nullLine_parallel hdim g A hA hrank hL
  have hker (x : M) : curvatureOperatorKernelAt g x ⟨A x, hA x⟩ =
      (twoFormMetricData g x).orthogonal (curvatureOperatorImageAt g x ⟨A x, hA x⟩) := by
    rw [← curvatureOperatorEndomorphismAt_ker,curvatureOperatorImageAt_eq_range]
    exact ker_eq_metric_orthogonal_range _ _ (curvatureOperatorEndomorphismAt_isSymmetric g x _)
  intro γ hγ a b hab
  let e := (Riemannian.Variation.parallelTransportLinearEquivBetween
    g γ hγ hab).toContinuousLinearEquiv
  let F := e.continuousAlternatingMapCongrLeft (ι := Fin 2) (F := ℝ)
  change Submodule.map F.toLinearMap
      (curvatureOperatorKernelAt g (γ a) ⟨A (γ a), hA (γ a)⟩) =
    curvatureOperatorKernelAt g (γ b) ⟨A (γ b), hA (γ b)⟩
  rw [hker (γ a),hker (γ b)]
  rw [(twoFormMetricData g (γ a)).map_orthogonal_of_inner_eq (twoFormMetricData g (γ b))
    F.toLinearEquiv (by
      intro u v
      exact twoFormMetricData_inner_congrLeft g g (γ a) (γ b) e.toLinearEquiv
        (fun X Y => Riemannian.Variation.parallelTransportLinearEquivBetween_inner
          g γ hγ hab X Y) u v)]
  rw [hImage γ hγ hab]

end RicciFlow.VolumeDichotomy
