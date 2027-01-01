import Continuation.SignatureJacobiEquation.All
import Continuation.SignatureTensorFibers.TensorFibers
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness

/-! Smoothness of the original curvature operator as a section of the iterated Hom bundle. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private local instance normEnd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedAddCommGroup (G →L[ℝ] G) := ContinuousLinearMap.toNormedAddCommGroup
private local instance spaceEnd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] :
    NormedSpace ℝ (G →L[ℝ] G) := ContinuousLinearMap.toNormedSpace
private local instance normTwo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] :
    NormedAddCommGroup (G →L[ℝ] K →L[ℝ] K) := ContinuousLinearMap.toNormedAddCommGroup
private local instance spaceTwo {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] :
    NormedSpace ℝ (G →L[ℝ] K →L[ℝ] K) := ContinuousLinearMap.toNormedSpace

/-- The original curvature of any smooth connection is smooth in the original Hom bundle. -/
theorem riemannOp_contMDiff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V) [cov.ContMDiffCovariantDerivative ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] F →L[ℝ] F)) ∞
      (fun x => (⟨x, riemannOp cov x⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] F →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] V y →L[ℝ] V y))) := by
  have heq (x : M) : riemannOp cov x = cov.curvatureTensorCLM x := by
    ext u v z
    rw [riemannOp_eq_curvatureTensor, CovariantDerivative.curvatureTensorCLM_apply]
  apply cov.contMDiff_curvatureTensorCLM.congr
  intro x
  rw [heq]

private local instance tangentNorm (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance tangentSpace (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

/-- The actual original metric curvature is a smooth section of its original operator bundle. -/
theorem riemannOp_section_contMDiff (g : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x => (⟨x, riemannOp (DifferentialGeometry.Geometry.Connection.LeviCivita g) x⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] E)
          (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ]
            TangentSpace I y →L[ℝ] TangentSpace I y))) :=
  riemannOp_contMDiff (DifferentialGeometry.Geometry.Connection.LeviCivita g)

end DifferentialGeometry.Geometry.Curvature
