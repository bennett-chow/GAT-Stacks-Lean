import SpinCIndex.evidence.ProLocalGaussianSmoothConsumer
import SpinCIndex.evidence.ProLocalParametrixConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProLocalParametrixDerivativeConsumer

/-! The ACTUAL local parametrix residual and original-L2 regularity.

F is the proved time derivative minus the SAME raw connection-Laplacian-minus-
potential acting on P_N. It is not defined to be a desired terminal source.
Uniform small-time bounds and the original global-square comparison stay open. -/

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
namespace IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer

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

/-- The actual defect of the finite parametrix for L=rawBundleConnLap-K. -/
def localPositiveParametrixResidual
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N : ℕ)
    (p : (d.centerDomain × positiveSpinors) × positiveTimeDomain) (y : M) : C.positiveCore.Fiber y :=
  localPositiveParametrixTimeDerivative d K N p.1 p.2 y -
    (rawBundleConnLap g A.positiveCovariantDerivative (localPositiveParametrix d K N p) y -
      K y (localPositiveParametrix d K N p y))

/-- The defined residual really is the ordinary time derivative minus the
spatial operator on the SAME time-dependent section, at every positive time. -/
theorem localPositiveParametrixResidual_eq_deriv_sub
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N : ℕ)
    (p : (d.centerDomain × positiveSpinors) × positiveTimeDomain) (y : M) :
    localPositiveParametrixResidual d K N p y =
      deriv (fun t => localPositiveParametrixTime d K N p.1 t y) (p.2 : ℝ) -
        (rawBundleConnLap g A.positiveCovariantDerivative
          (localPositiveParametrixTime d K N p.1 p.2) y -
            K y (localPositiveParametrixTime d K N p.1 p.2 y)) := by
  rw [(localPositiveParametrixTime_hasDerivAt d K N p.1 y p.2.property).deriv]
  rw [show localPositiveParametrixTime d K N p.1 p.2 = localPositiveParametrix d K N p from
    funext (fun y => localPositiveParametrixTime_eq d K N p.1 p.2 y)]
  rfl

/-- Actual residuals are jointly smooth on positive time, including the full
spatial operator and across the cutoff boundary. -/
theorem localPositiveParametrixResidual_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (N : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localPositiveParametrixResidual d K N z.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  simpa only [localPositiveParametrixResidual, Function.iterate_one,
    neg_one_smul, sub_eq_add_neg] using
    (localPositiveParametrixTimeDerivative_smooth d hcov hK N).add_bundle
      ((contMDiff_const (c := (-1 : ℝ))).smul_bundle
        (localPositiveParametrix_iterate_smooth d hcov hK N 1))

/-- All finite raw spatial powers of the actual residual retain the same
joint positive-time regularity. This supplies no small-time bound by itself. -/
theorem localPositiveParametrixResidual_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (N j : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, ((fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x))^[j])
          (localPositiveParametrixResidual d K N z.1) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × positiveSpinors) × positiveTimeDomain)
    (F := positiveSpinors) (V := C.positiveCore.Fiber) g A.positiveCovariantDerivative hcov K hK
    isOpen_univ (localPositiveParametrixResidual_smooth d hcov hK N).contMDiffOn j

/-- Every actual residual iterate has its original smooth-L2 values and a
jointly continuous original-Hilbert family. No graph or H4 norm is substituted. -/
theorem localPositiveParametrixResidual_iterate_L2_continuous [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (N j : ℕ) :
    ∃ s : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y =
        ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
          (localPositiveParametrixResidual d K N p) y) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (s p)) := by
  obtain ⟨s, hs, _⟩ := originalPositiveJointSection_smoothL2
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × positiveSpinors) × positiveTimeDomain) C g
    (fun p => ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
      (localPositiveParametrixResidual d K N p))
    (localPositiveParametrixResidual_iterate_smooth d hcov hK N j)
  refine ⟨s, hs, ?_⟩
  apply originalPositiveSmoothL2_continuous_of_joint_smooth
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ))
  simpa only [hs] using localPositiveParametrixResidual_iterate_smooth d hcov hK N j

#check @localPositiveParametrixResidual
#print localPositiveParametrixResidual
#print axioms localPositiveParametrixResidual
#check @localPositiveParametrixResidual_eq_deriv_sub
#print axioms localPositiveParametrixResidual_eq_deriv_sub
#check @localPositiveParametrixResidual_smooth
#print axioms localPositiveParametrixResidual_smooth
#check @localPositiveParametrixResidual_iterate_smooth
#print axioms localPositiveParametrixResidual_iterate_smooth
#check @localPositiveParametrixResidual_iterate_L2_continuous
#print axioms localPositiveParametrixResidual_iterate_L2_continuous

/-- The actual defect of the finite parametrix for L=rawBundleConnLap-K. -/
def localNegativeParametrixResidual
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N : ℕ)
    (p : (d.centerDomain × negativeSpinors) × positiveTimeDomain) (y : M) : C.negativeCore.Fiber y :=
  localNegativeParametrixTimeDerivative d K N p.1 p.2 y -
    (rawBundleConnLap g A.negativeCovariantDerivative (localNegativeParametrix d K N p) y -
      K y (localNegativeParametrix d K N p y))

/-- The defined residual really is the ordinary time derivative minus the
spatial operator on the SAME time-dependent section, at every positive time. -/
theorem localNegativeParametrixResidual_eq_deriv_sub
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N : ℕ)
    (p : (d.centerDomain × negativeSpinors) × positiveTimeDomain) (y : M) :
    localNegativeParametrixResidual d K N p y =
      deriv (fun t => localNegativeParametrixTime d K N p.1 t y) (p.2 : ℝ) -
        (rawBundleConnLap g A.negativeCovariantDerivative
          (localNegativeParametrixTime d K N p.1 p.2) y -
            K y (localNegativeParametrixTime d K N p.1 p.2 y)) := by
  rw [(localNegativeParametrixTime_hasDerivAt d K N p.1 y p.2.property).deriv]
  rw [show localNegativeParametrixTime d K N p.1 p.2 = localNegativeParametrix d K N p from
    funext (fun y => localNegativeParametrixTime_eq d K N p.1 p.2 y)]
  rfl

/-- Actual residuals are jointly smooth on positive time, including the full
spatial operator and across the cutoff boundary. -/
theorem localNegativeParametrixResidual_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (N : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localNegativeParametrixResidual d K N z.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  simpa only [localNegativeParametrixResidual, Function.iterate_one,
    neg_one_smul, sub_eq_add_neg] using
    (localNegativeParametrixTimeDerivative_smooth d hcov hK N).add_bundle
      ((contMDiff_const (c := (-1 : ℝ))).smul_bundle
        (localNegativeParametrix_iterate_smooth d hcov hK N 1))

/-- All finite raw spatial powers of the actual residual retain the same
joint positive-time regularity. This supplies no small-time bound by itself. -/
theorem localNegativeParametrixResidual_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (N j : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, ((fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x))^[j])
          (localNegativeParametrixResidual d K N z.1) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × negativeSpinors) × positiveTimeDomain)
    (F := negativeSpinors) (V := C.negativeCore.Fiber) g A.negativeCovariantDerivative hcov K hK
    isOpen_univ (localNegativeParametrixResidual_smooth d hcov hK N).contMDiffOn j

/-- Every actual residual iterate has its original smooth-L2 values and a
jointly continuous original-Hilbert family. No graph or H4 norm is substituted. -/
theorem localNegativeParametrixResidual_iterate_L2_continuous [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (N j : ℕ) :
    ∃ s : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y =
        ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
          (localNegativeParametrixResidual d K N p) y) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (s p)) := by
  obtain ⟨s, hs, _⟩ := originalNegativeJointSection_smoothL2
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × negativeSpinors) × positiveTimeDomain) C g
    (fun p => ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
      (localNegativeParametrixResidual d K N p))
    (localNegativeParametrixResidual_iterate_smooth d hcov hK N j)
  refine ⟨s, hs, ?_⟩
  apply originalNegativeSmoothL2_continuous_of_joint_smooth
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ))
  simpa only [hs] using localNegativeParametrixResidual_iterate_smooth d hcov hK N j

#check @localNegativeParametrixResidual
#print localNegativeParametrixResidual
#print axioms localNegativeParametrixResidual
#check @localNegativeParametrixResidual_eq_deriv_sub
#print axioms localNegativeParametrixResidual_eq_deriv_sub
#check @localNegativeParametrixResidual_smooth
#print axioms localNegativeParametrixResidual_smooth
#check @localNegativeParametrixResidual_iterate_smooth
#print axioms localNegativeParametrixResidual_iterate_smooth
#check @localNegativeParametrixResidual_iterate_L2_continuous
#print axioms localNegativeParametrixResidual_iterate_L2_continuous

end IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
