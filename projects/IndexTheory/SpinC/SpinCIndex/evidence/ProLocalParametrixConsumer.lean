import SpinCIndex.evidence.ProLocalGaussianSmoothConsumer
import IndexTheory.Connection.ConnectionPotentialLaplacianParameter

/-! The actual finite local spinor parametrix, with its heat prefactor.

This constructs the smooth section and its original smooth-L2 realizations.
It does not assert the residual equation, Hilbert parameter differentiability,
or identification of the connection Laplacian with the original Dirac square. -/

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
namespace IndexTheory.SpinCIndex.ProLocalParametrixConsumer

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

/-- The original finite cutoff parametrix through order N, including the
four-dimensional heat prefactor and every actual recursive coefficient. -/
def localPositiveParametrix
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (N : ℕ)
    (p : (d.centerDomain × positiveSpinors) × positiveTimeDomain) (y : M) : C.positiveCore.Fiber y :=
  ((4 * Real.pi * (p.2 : ℝ)) ^ 2)⁻¹ •
    ∑ k ∈ Finset.range (N + 1), (p.2 : ℝ) ^ k •
      (Real.exp (-jointBranchPhase g hEnorm B ((p.1.1 : M), y) / (2 * (p.2 : ℝ))) •
        localPositiveCutoffCoefficient d K (fun _ => p.1.2) k p.1.1 y)

/-- The SAME full finite parametrix is globally jointly smooth in center,
source vector, positive time and output. The singular time zero is excluded. -/
theorem localPositiveParametrix_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (N : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localPositiveParametrix d K N z.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  have ht : ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M => (z.1.2 : ℝ)) :=
    contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_fst)
  have hp : ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        ((4 * Real.pi * (z.1.2 : ℝ)) ^ 2)⁻¹) :=
    ((contMDiff_const.mul ht).pow 2).inv₀ (fun z =>
      pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) z.1.2.property.ne'))
  unfold localPositiveParametrix
  apply hp.smul_bundle
  apply contMDiff_snd.sum_bundle (Finset.range (N + 1))
  intro k _
  exact (ht.pow k).smul_bundle (localPositiveCutoffGaussian_smooth d hcov hK k)

/-- Every finite power of the SAME raw connection Laplacian minus potential
preserves joint positive-time smoothness of the actual finite parametrix. -/
theorem localPositiveParametrix_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (N j : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, ((fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x))^[j])
          (localPositiveParametrix d K N z.1) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × positiveSpinors) × positiveTimeDomain)
    (F := positiveSpinors) (V := C.positiveCore.Fiber) g A.positiveCovariantDerivative hcov K hK
    isOpen_univ (localPositiveParametrix_smooth d hcov hK N).contMDiffOn j

/-- The actual finite parametrix and all its raw spatial iterates have original
smooth-L2 representatives, exact section values and the original integral norm.
This alone is not Hilbert parameter differentiability or an H4 identification. -/
theorem localPositiveParametrix_iterate_smoothL2 [CompactSpace M]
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
      ∀ p, ‖positiveSmoothEmbedding C g (s p)‖ ^ 2 =
        ∫ y, ‖((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
          (localPositiveParametrix d K N p) y‖ ^ 2 ∂riemannianVolumeMeasure I M g := by
  exact originalPositiveJointSection_smoothL2 C g _
    (localPositiveParametrix_iterate_smooth d hcov hK N j)

#check @localPositiveParametrix
#print localPositiveParametrix
#print axioms localPositiveParametrix
#check @localPositiveParametrix_smooth
#print axioms localPositiveParametrix_smooth
#check @localPositiveParametrix_iterate_smooth
#print axioms localPositiveParametrix_iterate_smooth
#check @localPositiveParametrix_iterate_smoothL2
#print axioms localPositiveParametrix_iterate_smoothL2

/-- The original finite cutoff parametrix through order N, including the
four-dimensional heat prefactor and every actual recursive coefficient. -/
def localNegativeParametrix
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (N : ℕ)
    (p : (d.centerDomain × negativeSpinors) × positiveTimeDomain) (y : M) : C.negativeCore.Fiber y :=
  ((4 * Real.pi * (p.2 : ℝ)) ^ 2)⁻¹ •
    ∑ k ∈ Finset.range (N + 1), (p.2 : ℝ) ^ k •
      (Real.exp (-jointBranchPhase g hEnorm B ((p.1.1 : M), y) / (2 * (p.2 : ℝ))) •
        localNegativeCutoffCoefficient d K (fun _ => p.1.2) k p.1.1 y)

/-- The SAME full finite parametrix is globally jointly smooth in center,
source vector, positive time and output. The singular time zero is excluded. -/
theorem localNegativeParametrix_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (N : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localNegativeParametrix d K N z.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  have ht : ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M => (z.1.2 : ℝ)) :=
    contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_fst)
  have hp : ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        ((4 * Real.pi * (z.1.2 : ℝ)) ^ 2)⁻¹) :=
    ((contMDiff_const.mul ht).pow 2).inv₀ (fun z =>
      pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) z.1.2.property.ne'))
  unfold localNegativeParametrix
  apply hp.smul_bundle
  apply contMDiff_snd.sum_bundle (Finset.range (N + 1))
  intro k _
  exact (ht.pow k).smul_bundle (localNegativeCutoffGaussian_smooth d hcov hK k)

/-- Every finite power of the SAME raw connection Laplacian minus potential
preserves joint positive-time smoothness of the actual finite parametrix. -/
theorem localNegativeParametrix_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (N j : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, ((fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x))^[j])
          (localNegativeParametrix d K N z.1) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × negativeSpinors) × positiveTimeDomain)
    (F := negativeSpinors) (V := C.negativeCore.Fiber) g A.negativeCovariantDerivative hcov K hK
    isOpen_univ (localNegativeParametrix_smooth d hcov hK N).contMDiffOn j

/-- The actual finite parametrix and all its raw spatial iterates have original
smooth-L2 representatives, exact section values and the original integral norm.
This alone is not Hilbert parameter differentiability or an H4 identification. -/
theorem localNegativeParametrix_iterate_smoothL2 [CompactSpace M]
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
      ∀ p, ‖negativeSmoothEmbedding C g (s p)‖ ^ 2 =
        ∫ y, ‖((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
          (localNegativeParametrix d K N p) y‖ ^ 2 ∂riemannianVolumeMeasure I M g := by
  exact originalNegativeJointSection_smoothL2 C g _
    (localNegativeParametrix_iterate_smooth d hcov hK N j)

#check @localNegativeParametrix
#print localNegativeParametrix
#print axioms localNegativeParametrix
#check @localNegativeParametrix_smooth
#print axioms localNegativeParametrix_smooth
#check @localNegativeParametrix_iterate_smooth
#print axioms localNegativeParametrix_iterate_smooth
#check @localNegativeParametrix_iterate_smoothL2
#print axioms localNegativeParametrix_iterate_smoothL2

end IndexTheory.SpinCIndex.ProLocalParametrixConsumer
