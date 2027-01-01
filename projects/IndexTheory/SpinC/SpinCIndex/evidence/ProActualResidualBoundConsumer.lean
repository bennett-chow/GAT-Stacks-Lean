import SpinCIndex.evidence.ProLocalResidualIterateAssemblyConsumer
import SpinCIndex.evidence.ProResidualAmplitudeWeightConsumer
import SpinCIndex.evidence.ProResidualFiniteNormConsumer
noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
open IndexTheory.SpinCIndex.ProJointSmoothL2Consumer
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation MeasureTheory
open Filter DifferentialGeometry.Geometry.Connection
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
open IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProSupportedSectionConsumer
open IndexTheory.SpinCIndex.FamilyCutoffProbe
open IndexTheory.SpinCIndex.ProLocalGaussianSmoothConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixDerivativeConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProLocalNativeTransportConsumer
open IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalResidualIdentityConsumer
open IndexTheory.SpinCIndex.ProLocalResidualSupportConsumer
open IndexTheory.SpinCIndex.ProLocalTerminalAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalCommutatorAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalPhaseAmplitudeConsumer
open IndexTheory.SpinCIndex.ProGaussianCommutatorAssemblyConsumer
open IndexTheory.SpinCIndex.ProLocalResidualAssemblyConsumer
open IndexTheory.SpinCIndex.ProIteratedOperatorAssemblyConsumer
open IndexTheory.SpinCIndex.ProLocalResidualIterateAssemblyConsumer
open IndexTheory.SpinCIndex.ProResidualAmplitudeWeightConsumer
open IndexTheory.SpinCIndex.ProResidualFiniteNormConsumer
namespace IndexTheory.SpinCIndex.ProActualResidualBoundConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors




/-- Compact uniform bounds for the ACTUAL N=6 residual and its first two
raw spatial powers: t^4, t^2, 1. The same center family, source unit ball,
original output norm, Gaussian phase, cutoff and connection are retained.
No residual estimate is an input. The global complex Dirac-square comparison
and the closed-domain graph/H4 estimates are still separate Pro obligations. -/
theorem localPositiveActualResidual_six_uniform_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 →
      ∀ t : positiveTimeDomain, (t : ℝ) ≤ 1 → ∀ y : M, ∀ j ≤ 2,
      ‖((L^[j]) (localPositiveParametrixResidual d K 6 ((p, ξ), t))) y‖ ≤
        Cb * (t : ℝ)^(4 - 2*j) := by
  let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
  obtain ⟨CT, hCT, hT⟩ := localPositiveTerminalResidualWeight_bound d hcov hK hKc
  choose CB hCB hB using fun k : ℕ => localPositiveCutoffCommutatorResidualWeight_bound d hcov hK hKc k
  choose CC hCC hC using fun k : ℕ => localPositivePhaseResidualWeight_bound d hcov hK hKc k
  let Cb := ((4 * Real.pi)^2)⁻¹ * (CT + ∑ k ∈ Finset.range 7, (CB k + CC k))
  have hCb : 0 ≤ Cb := mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (add_nonneg hCT (Finset.sum_nonneg fun k _ => add_nonneg (hCB k) (hCC k)))
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ t ht1 y j hj
  by_cases hy : ((p : M), y) ∈ d.outputDomain
  · have hyn : y ∈ (localFamilyChart d p).target := by rw [localFamilyChart_target]; exact hy
    have hr := localPositiveParametrixResidual_iterate_amplitudes_on_chart d hcov hK 6 j (p, ξ) t hyn
    rw [hr]
    exact residual_six_finite_norm_bound t.property j _ _ _ CT CB CC
      (hT p hp ξ hξ t t.property ht1 y j hj)
      (fun k _ => hB k p hp ξ hξ t t.property ht1 y j hj)
      (fun k _ => hC k p hp ξ hξ t t.property ht1 y j hj)
  · have hz := localPositiveParametrixResidual_iterate_eq_zero_outside d hcov K 6 j ((p, ξ), t) hy
    rw [hz, norm_zero]
    exact mul_nonneg hCb (pow_nonneg t.property.le _)

#check @localPositiveActualResidual_six_uniform_bound
#print axioms localPositiveActualResidual_six_uniform_bound

/-- Compact uniform bounds for the ACTUAL N=6 residual and its first two
raw spatial powers: t^4, t^2, 1. The same center family, source unit ball,
original output norm, Gaussian phase, cutoff and connection are retained.
No residual estimate is an input. The global complex Dirac-square comparison
and the closed-domain graph/H4 estimates are still separate Pro obligations. -/
theorem localNegativeActualResidual_six_uniform_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 →
      ∀ t : positiveTimeDomain, (t : ℝ) ≤ 1 → ∀ y : M, ∀ j ≤ 2,
      ‖((L^[j]) (localNegativeParametrixResidual d K 6 ((p, ξ), t))) y‖ ≤
        Cb * (t : ℝ)^(4 - 2*j) := by
  let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
  obtain ⟨CT, hCT, hT⟩ := localNegativeTerminalResidualWeight_bound d hcov hK hKc
  choose CB hCB hB using fun k : ℕ => localNegativeCutoffCommutatorResidualWeight_bound d hcov hK hKc k
  choose CC hCC hC using fun k : ℕ => localNegativePhaseResidualWeight_bound d hcov hK hKc k
  let Cb := ((4 * Real.pi)^2)⁻¹ * (CT + ∑ k ∈ Finset.range 7, (CB k + CC k))
  have hCb : 0 ≤ Cb := mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (add_nonneg hCT (Finset.sum_nonneg fun k _ => add_nonneg (hCB k) (hCC k)))
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ t ht1 y j hj
  by_cases hy : ((p : M), y) ∈ d.outputDomain
  · have hyn : y ∈ (localFamilyChart d p).target := by rw [localFamilyChart_target]; exact hy
    have hr := localNegativeParametrixResidual_iterate_amplitudes_on_chart d hcov hK 6 j (p, ξ) t hyn
    rw [hr]
    exact residual_six_finite_norm_bound t.property j _ _ _ CT CB CC
      (hT p hp ξ hξ t t.property ht1 y j hj)
      (fun k _ => hB k p hp ξ hξ t t.property ht1 y j hj)
      (fun k _ => hC k p hp ξ hξ t t.property ht1 y j hj)
  · have hz := localNegativeParametrixResidual_iterate_eq_zero_outside d hcov K 6 j ((p, ξ), t) hy
    rw [hz, norm_zero]
    exact mul_nonneg hCb (pow_nonneg t.property.le _)

#check @localNegativeActualResidual_six_uniform_bound
#print axioms localNegativeActualResidual_six_uniform_bound

end IndexTheory.SpinCIndex.ProActualResidualBoundConsumer
