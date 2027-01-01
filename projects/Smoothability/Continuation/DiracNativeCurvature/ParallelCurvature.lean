import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Parallel bundle endomorphisms commute with the actual curvature tensor. -/
noncomputable section
open Bundle FiberBundle
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

/-- A smooth parallel bundle endomorphism commutes with the original pointwise curvature.
Parallelism is tested on genuine smooth sections; no curvature compatibility is assumed. -/
theorem curvatureTensor_commutes_of_parallel (P : ∀ x, V x →L[ℝ] V x)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (P x)))
    (hparallel : ∀ (σ : ∀ y, V y),
      ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y => TotalSpace.mk' F y (σ y)) →
      ∀ (x : M) (v : TangentSpace I x),
        cov (fun y => P y (σ y)) x v = P x (cov σ x v))
    (x : M) (u v : TangentSpace I x) (z : V x) :
    cov.curvatureTensor x u v (P x z) = P x (cov.curvatureTensor x u v z) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E v
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F z
  have hinner (Z : ∀ y, TangentSpace I y) :
      (fun y => cov (fun w => P w (σ w)) y (Z y)) =
        fun y => P y (cov σ y (Z y)) :=
    funext fun y => hparallel σ hσ y (Z y)
  rw [curvatureTensor_apply cov x hX hY (hP.clm_bundle_apply hσ),
    curvatureTensor_apply cov x hX hY hσ, curvatureOperator_apply, curvatureOperator_apply,
    hinner Y, hinner X, hparallel _ (cov.contMDiff_apply hY hσ),
    hparallel _ (cov.contMDiff_apply hX hσ), hparallel σ hσ]
  rw [map_sub, map_sub]

end CovariantDerivative
