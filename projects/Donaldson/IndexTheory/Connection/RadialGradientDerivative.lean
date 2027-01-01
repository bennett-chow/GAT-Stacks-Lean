import DifferentialGeometry.Geometry.Exponential.BranchEnergy
import DifferentialGeometry.Geometry.Connection.AlongCurve
import DifferentialGeometry.Geometry.Comparison.NormalCoordinates.Intrinsic

/-! # Covariant radial differentiation and the gradient of branch energy -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- Along the actual intrinsic radial geodesic, the covariant derivative at
unit time is differentiation in the gradient of half squared radial distance. -/
theorem derivAlongWithin_intrinsicGeodesic_one
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (cov : CovariantDerivative I F V)
    {v : TangentSpace I p}
    (hv : tangentSpaceModelContinuousLinearEquiv (I := I) p v ∈ B.hom.source)
    {σ : ∀ y, V y}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ)
      (intrinsicGeodesic g hEnorm p v 1)) :
    cov.derivAlongWithin (intrinsicGeodesic g hEnorm p v)
      (fun s => σ (intrinsicGeodesic g hEnorm p v s)) (Icc (0 : ℝ) 1) 1 =
      cov σ (intrinsicGeodesic g hEnorm p v 1)
        (gradientFun g (branchEnergy g B) (intrinsicGeodesic g hEnorm p v 1)) := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (intrinsicGeodesic g hEnorm p v) 1 :=
    ((intrinsicGeodesic_contMDiffOn g hEnorm p v).contMDiffAt
      Filter.univ_mem).mdifferentiableAt one_ne_zero
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) 1 :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 ⟨by norm_num, le_rfl⟩)
  rw [cov.derivAlongWithin_section hγ.mdifferentiableWithinAt hσ,
    mfderivWithin_eq_mfderiv huniq hγ]
  have hg := grad_branchEnergy B hv
  change gradientFun g (branchEnergy g B) (intrinsicGeodesic g hEnorm p v 1) = _ at hg
  rw [hg]
  rfl

end DifferentialGeometry.Geometry.Connection
