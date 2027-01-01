import IndexTheory.SpinCIndex.ExponentialPhase
import DifferentialGeometry.Geometry.Connection.AlongCurve

/-!
# Radial covariant differentiation in the actual phase direction

The same supplied exponential branch and frame determine the curve. For the
original covariant derivative and an actually differentiable section, its
along-curve derivative at time one is its covariant derivative in the gradient
of the original branch energy. The time set retains its unique derivative
hypothesis, so the identity applies to one-sided interval endpoints as well.
No new connection or surrogate phase is introduced.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V I]

section IntrinsicMetricNorm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The original covariant derivative along the actual radial chart curve
equals the original derivative in the phase-gradient direction at time one. -/
theorem derivAlongWithin_exponentialChartInFrame_section
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) {v : E}
    (hv : v ∈ (exponentialChartInFrame B f).source)
    (cov : CovariantDerivative I F V) {σ : ∀ x : M, V x}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) (exponentialChartInFrame B f v))
    {J : Set ℝ} (hJ : UniqueDiffWithinAt ℝ J 1) :
    let γ := fun t : ℝ => exponentialChartInFrame B f (t • v)
    cov.derivAlongWithin γ (fun t => σ (γ t)) J 1 =
      cov σ (γ 1) (gradientFun g (branchEnergy g B) (γ 1)) := by
  let Φ := exponentialChartInFrame B f
  let γ := fun t : ℝ => Φ (t • v)
  have ht : (1 : ℝ) • v ∈ Φ.source := by simpa only [one_smul, Φ] using hv
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ v
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) L 1 :=
    L.contMDiff.mdifferentiableAt one_ne_zero
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 1 :=
    (Φ.mdifferentiableAt (by simp) ht).comp 1 hL
  have hσ' : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) (γ 1) := by
    simpa only [γ, Φ, one_smul] using hσ
  have hvel : mfderivWithin 𝓘(ℝ, ℝ) I γ J 1
      ((NormedSpace.fromTangentSpace (1 : ℝ)).symm 1) =
      coordinateVectorField Φ v (γ 1) := by
    rw [mfderivWithin_eq_mfderiv hJ.uniqueMDiffWithinAt hγ]
    exact coordinateVectorField_axis_velocity Φ v ht
  have hgrad : coordinateVectorField Φ v (γ 1) =
      gradientFun g (branchEnergy g B) (γ 1) := by
    change (coordinateVectorField Φ v (Φ ((1 : ℝ) • v)) : E) =
      gradientFun g (branchEnergy g B) (Φ ((1 : ℝ) • v))
    rw [one_smul]
    exact (exponentialChartInFrame_gradient B f hv).symm
  have h := cov.derivAlongWithin_section (J := J) hγ.mdifferentiableWithinAt hσ'
  rw [hvel, hgrad] at h
  exact h

end IntrinsicMetricNorm
end IndexTheory.SpinCIndex
