import SpinCIndex.evidence.ProLocalParametrixConsumer
import SpinCIndex.evidence.ProJointL2ContinuityConsumer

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
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
namespace IndexTheory.SpinCIndex.ProRawParametrixGraphConsumer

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

/-- Every actual parametrix iterate has its original smooth-L2 values and a
jointly continuous original-Hilbert family. No graph or H4 norm is substituted. -/
theorem localPositiveParametrix_iterate_L2_continuous [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (N j : ℕ) :
    ∃ s : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y =
        ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
          (localPositiveParametrix d K N p) y) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (s p)) := by
  obtain ⟨s, hs, _⟩ := originalPositiveJointSection_smoothL2
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × positiveSpinors) × positiveTimeDomain) C g
    (fun p => ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
      (localPositiveParametrix d K N p))
    (localPositiveParametrix_iterate_smooth d hcov hK N j)
  refine ⟨s, hs, ?_⟩
  apply originalPositiveSmoothL2_continuous_of_joint_smooth
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ))
  simpa only [hs] using localPositiveParametrix_iterate_smooth d hcov hK N j

/-- An actual original smooth-L² family representing P_N-2 L P_N+L² P_N
is jointly continuous at every positive time. This is a RAW polynomial identity;
no comparison with the domain of the closed (1+P)² operator is asserted. -/
theorem localPositiveParametrix_rawGraphPolynomial [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) :
    let L := fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x)
    ∃ v : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (v p) y =
        localPositiveParametrix d K N p y -
        (2 : ℝ) • L (localPositiveParametrix d K N p) y +
        ((L^[2]) (localPositiveParametrix d K N p)) y) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (v p)) := by
  choose s hs hc using fun j : ℕ => localPositiveParametrix_iterate_L2_continuous d hcov hK N j
  let v := fun p => s 0 p - (2 : ℂ) • s 1 p + s 2 p
  have hv p : positiveSmoothEmbedding C g (v p) = positiveSmoothEmbedding C g (s 0 p) -
      (2 : ℂ) • positiveSmoothEmbedding C g (s 1 p) + positiveSmoothEmbedding C g (s 2 p) := by
    dsimp only [v]
    rw [( positiveSmoothEmbedding C g).map_add,
      (positiveSmoothEmbedding C g).map_sub, (positiveSmoothEmbedding C g).map_smul]
  refine ⟨v, ?_, ?_⟩
  · intro p y
    change toSection I (riemannianVolumeMeasure I M g) (s 0 p) y -
      (2 : ℂ) • toSection I (riemannianVolumeMeasure I M g) (s 1 p) y +
      toSection I (riemannianVolumeMeasure I M g) (s 2 p) y = _
    rw [hs, hs, hs]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    norm_cast
  · simp only [hv]
    apply Continuous.add
    · apply Continuous.sub (hc 0)
      exact (hc 1).const_smul (2 : ℂ)
    · exact hc 2
#check @localPositiveParametrix_iterate_L2_continuous
#print axioms localPositiveParametrix_iterate_L2_continuous
#check @localPositiveParametrix_rawGraphPolynomial
#print axioms localPositiveParametrix_rawGraphPolynomial

/-- Every actual parametrix iterate has its original smooth-L2 values and a
jointly continuous original-Hilbert family. No graph or H4 norm is substituted. -/
theorem localNegativeParametrix_iterate_L2_continuous [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (N j : ℕ) :
    ∃ s : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y =
        ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
          (localNegativeParametrix d K N p) y) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (s p)) := by
  obtain ⟨s, hs, _⟩ := originalNegativeJointSection_smoothL2
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × negativeSpinors) × positiveTimeDomain) C g
    (fun p => ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
      (localNegativeParametrix d K N p))
    (localNegativeParametrix_iterate_smooth d hcov hK N j)
  refine ⟨s, hs, ?_⟩
  apply originalNegativeSmoothL2_continuous_of_joint_smooth
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ))
  simpa only [hs] using localNegativeParametrix_iterate_smooth d hcov hK N j

/-- An actual original smooth-L² family representing P_N-2 L P_N+L² P_N
is jointly continuous at every positive time. This is a RAW polynomial identity;
no comparison with the domain of the closed (1+P)² operator is asserted. -/
theorem localNegativeParametrix_rawGraphPolynomial [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) :
    let L := fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x)
    ∃ v : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (v p) y =
        localNegativeParametrix d K N p y -
        (2 : ℝ) • L (localNegativeParametrix d K N p) y +
        ((L^[2]) (localNegativeParametrix d K N p)) y) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (v p)) := by
  choose s hs hc using fun j : ℕ => localNegativeParametrix_iterate_L2_continuous d hcov hK N j
  let v := fun p => s 0 p - (2 : ℂ) • s 1 p + s 2 p
  have hv p : negativeSmoothEmbedding C g (v p) = negativeSmoothEmbedding C g (s 0 p) -
      (2 : ℂ) • negativeSmoothEmbedding C g (s 1 p) + negativeSmoothEmbedding C g (s 2 p) := by
    dsimp only [v]
    rw [( negativeSmoothEmbedding C g).map_add,
      (negativeSmoothEmbedding C g).map_sub, (negativeSmoothEmbedding C g).map_smul]
  refine ⟨v, ?_, ?_⟩
  · intro p y
    change toSection I (riemannianVolumeMeasure I M g) (s 0 p) y -
      (2 : ℂ) • toSection I (riemannianVolumeMeasure I M g) (s 1 p) y +
      toSection I (riemannianVolumeMeasure I M g) (s 2 p) y = _
    rw [hs, hs, hs]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq]
    norm_cast
  · simp only [hv]
    apply Continuous.add
    · apply Continuous.sub (hc 0)
      exact (hc 1).const_smul (2 : ℂ)
    · exact hc 2
#check @localNegativeParametrix_iterate_L2_continuous
#print axioms localNegativeParametrix_iterate_L2_continuous
#check @localNegativeParametrix_rawGraphPolynomial
#print axioms localNegativeParametrix_rawGraphPolynomial

end IndexTheory.SpinCIndex.ProRawParametrixGraphConsumer
