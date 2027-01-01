import SpinCIndex.evidence.ProActualResidualBoundConsumer
import SpinCIndex.evidence.ProSmoothL2NormConsumer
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
open IndexTheory.SpinCIndex.ProActualResidualBoundConsumer
open IndexTheory.SpinCIndex.ProSmoothL2NormConsumer
namespace IndexTheory.SpinCIndex.ProActualResidualL2BoundConsumer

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





/-- The actual residual powers have jointly continuous representatives in
the ORIGINAL Hermitian L² completion and uniform t^4,t^2,1 norm bounds, with
the original volume factor. Empty or zero-volume manifolds are permitted.
This does not claim closed Dirac-square or graph/H4 membership. -/
theorem localPositiveActualResidual_six_L2_family_bound [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) :
    let L := fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x)
    ∃ Cb ≥ 0, ∃ s : ℕ → ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ j p y, toSection I (riemannianVolumeMeasure I M g) (s j p) y =
        ((L^[j]) (localPositiveParametrixResidual d K 6 p)) y) ∧
      (∀ j, Continuous (fun p => positiveSmoothEmbedding C g (s j p))) ∧
      ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 →
        ∀ t : positiveTimeDomain, (t : ℝ) ≤ 1 → ∀ j ≤ 2,
        ‖positiveSmoothEmbedding C g (s j ((p, ξ), t))‖ ≤
          (Cb * Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal) * (t : ℝ)^(4 - 2*j) := by
  obtain ⟨Cb, hCb, hb⟩ := localPositiveActualResidual_six_uniform_bound d hcov hK hKc
  choose s hs hc using fun j : ℕ =>
    localPositiveParametrixResidual_iterate_L2_continuous d hcov hK 6 j
  refine ⟨Cb, hCb, s, hs, hc, ?_⟩
  intro p hp ξ hξ t ht1 j hj
  have hpoint : ∀ y, ‖toSection I (riemannianVolumeMeasure I M g) (s j ((p, ξ), t)) y‖ ≤
      Cb * (t : ℝ)^(4 - 2*j) := by
    intro y
    rw [hs]
    exact hb p hp ξ hξ t ht1 y j hj
  have hn := originalPositiveSmoothL2_norm_le_constant C g (s j ((p, ξ), t))
    (mul_nonneg hCb (pow_nonneg t.property.le _)) hpoint
  convert hn using 1
  ring

#check @localPositiveActualResidual_six_L2_family_bound
#print axioms localPositiveActualResidual_six_L2_family_bound

/-- The actual residual powers have jointly continuous representatives in
the ORIGINAL Hermitian L² completion and uniform t^4,t^2,1 norm bounds, with
the original volume factor. Empty or zero-volume manifolds are permitted.
This does not claim closed Dirac-square or graph/H4 membership. -/
theorem localNegativeActualResidual_six_L2_family_bound [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) :
    let L := fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x)
    ∃ Cb ≥ 0, ∃ s : ℕ → ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ j p y, toSection I (riemannianVolumeMeasure I M g) (s j p) y =
        ((L^[j]) (localNegativeParametrixResidual d K 6 p)) y) ∧
      (∀ j, Continuous (fun p => negativeSmoothEmbedding C g (s j p))) ∧
      ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 →
        ∀ t : positiveTimeDomain, (t : ℝ) ≤ 1 → ∀ j ≤ 2,
        ‖negativeSmoothEmbedding C g (s j ((p, ξ), t))‖ ≤
          (Cb * Real.sqrt ((riemannianVolumeMeasure I M g) Set.univ).toReal) * (t : ℝ)^(4 - 2*j) := by
  obtain ⟨Cb, hCb, hb⟩ := localNegativeActualResidual_six_uniform_bound d hcov hK hKc
  choose s hs hc using fun j : ℕ =>
    localNegativeParametrixResidual_iterate_L2_continuous d hcov hK 6 j
  refine ⟨Cb, hCb, s, hs, hc, ?_⟩
  intro p hp ξ hξ t ht1 j hj
  have hpoint : ∀ y, ‖toSection I (riemannianVolumeMeasure I M g) (s j ((p, ξ), t)) y‖ ≤
      Cb * (t : ℝ)^(4 - 2*j) := by
    intro y
    rw [hs]
    exact hb p hp ξ hξ t ht1 y j hj
  have hn := originalNegativeSmoothL2_norm_le_constant C g (s j ((p, ξ), t))
    (mul_nonneg hCb (pow_nonneg t.property.le _)) hpoint
  convert hn using 1
  ring

#check @localNegativeActualResidual_six_L2_family_bound
#print axioms localNegativeActualResidual_six_L2_family_bound

end IndexTheory.SpinCIndex.ProActualResidualL2BoundConsumer
