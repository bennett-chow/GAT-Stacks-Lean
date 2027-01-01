import SpinCIndex.evidence.ProLocalNativeCoefficientConsumer
import SpinCIndex.evidence.ProFramedPhaseConsumer
import SpinCIndex.evidence.ProLocalChartConsumer
import SpinCIndex.evidence.ProLocalCoefficientDataConsumer
import IndexTheory.SpinCIndex.ExponentialCoefficientTransport
import IndexTheory.SpinCIndex.TransportCoefficientLocality
import SpinCIndex.evidence.ProFramedSliceConsumer
import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! Transport and terminal-source residual for the SAME retained local family.

The native coefficients have proved local and cutoff equality to the actual
coefficients already in P_N. These equations retain the original connection,
phase, density and frame; uniform cutoff-residual estimates remain separate. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Integral.Measure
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
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProFramedSliceConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
namespace IndexTheory.SpinCIndex.ProLocalNativeTransportConsumer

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

local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)

/-- Every SAME-family native coefficient satisfies the exact covariant
transport recurrence for the actual branch phase and original connection. -/
theorem localPositiveNativeCoefficient_transport
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (a : positiveSpinors) {v : Model4}
    (hv : v ∈ (localFamilyChart d p).source) (n : ℕ) :
    A.positiveCovariantDerivative (localPositiveNativeCoefficient d K p a n)
        (localFamilyChart d p v) (gradientFun g
          (fun y => jointBranchPhase g hEnorm B ((p : M), y)) (localFamilyChart d p v)) +
      ((n : ℝ) + (laplacian (LeviCivita g) g
        (fun y => jointBranchPhase g hEnorm B ((p : M), y)) (localFamilyChart d p v) - 4) / 2) •
        localPositiveNativeCoefficient d K p a n (localFamilyChart d p v) =
      match n with
      | 0 => 0
      | j + 1 => rawBundleConnLap g A.positiveCovariantDerivative
          (localPositiveNativeCoefficient d K p a j) (localFamilyChart d p v) -
        K (localFamilyChart d p v) (localPositiveNativeCoefficient d K p a j (localFamilyChart d p v)) := by
  obtain ⟨hqi, hq, hrad, hcenter⟩ := localPositiveFrame_chart_data d p
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  have h := exponentialHeatCoefficient_gradient_transport
    (B.fixed p) ((q p).toContinuousLinearEquiv g).symm
    (Metric.ball (0 : Model4) (4 * d.radius)) Metric.isOpen_ball
    (localFamilyChart_center d p).2 hstar A.positiveCovariantDerivative hcov hK
    (realUnitaryCoframe (V := C.positiveCore.Fiber) (F := positiveSpinors) (localPositiveFrame d p)) hq hqi hrad hcenter a hv n
  unfold localPositiveNativeCoefficient
  simp only [Model4, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at h
  convert h using 1 <;> rfl

/-- The uncut Gaussian polynomial of those SAME native coefficients has its
exact terminal-source residual. Cutoff commutators remain part of full F_N. -/
theorem localPositiveNativeCoefficient_gaussian_residual
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (a : positiveSpinors) {v : Model4}
    (hv : v ∈ (localFamilyChart d p).source) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    let e := fun y => jointBranchPhase g hEnorm B ((p : M), y)
    let b := localPositiveNativeCoefficient d K p a
    deriv (fun s => bundleGaussianPolynomial 4 e b N s (localFamilyChart d p v)) t -
      (rawBundleConnLap g A.positiveCovariantDerivative (bundleGaussianPolynomial 4 e b N t)
          (localFamilyChart d p v) -
        K (localFamilyChart d p v) (bundleGaussianPolynomial 4 e b N t (localFamilyChart d p v))) =
      (-((4 * Real.pi * t) ^ ((-4 : ℝ) / 2) * Real.exp (-e (localFamilyChart d p v) / (2 * t))) * t ^ N) •
        (rawBundleConnLap g A.positiveCovariantDerivative (b N) (localFamilyChart d p v) -
          K (localFamilyChart d p v) (b N (localFamilyChart d p v))) := by
  obtain ⟨hqi, hq, hrad, hcenter⟩ := localPositiveFrame_chart_data d p
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  have h := exponentialHeatCoefficient_gaussian_residual
    (B.fixed p) ((q p).toContinuousLinearEquiv g).symm
    (Metric.ball (0 : Model4) (4 * d.radius)) Metric.isOpen_ball
    (localFamilyChart_center d p).2 hstar A.positiveCovariantDerivative hcov hK
    (realUnitaryCoframe (V := C.positiveCore.Fiber) (F := positiveSpinors) (localPositiveFrame d p)) hq hqi hrad hcenter a hv N ht
  unfold localPositiveNativeCoefficient
  simp only [Model4, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at h
  convert h using 1
  rfl

#check @localPositiveNativeCoefficient_transport
#print axioms localPositiveNativeCoefficient_transport
#check @localPositiveNativeCoefficient_gaussian_residual
#print axioms localPositiveNativeCoefficient_gaussian_residual

/-- Every SAME-family native coefficient satisfies the exact covariant
transport recurrence for the actual branch phase and original connection. -/
theorem localNegativeNativeCoefficient_transport
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (a : negativeSpinors) {v : Model4}
    (hv : v ∈ (localFamilyChart d p).source) (n : ℕ) :
    A.negativeCovariantDerivative (localNegativeNativeCoefficient d K p a n)
        (localFamilyChart d p v) (gradientFun g
          (fun y => jointBranchPhase g hEnorm B ((p : M), y)) (localFamilyChart d p v)) +
      ((n : ℝ) + (laplacian (LeviCivita g) g
        (fun y => jointBranchPhase g hEnorm B ((p : M), y)) (localFamilyChart d p v) - 4) / 2) •
        localNegativeNativeCoefficient d K p a n (localFamilyChart d p v) =
      match n with
      | 0 => 0
      | j + 1 => rawBundleConnLap g A.negativeCovariantDerivative
          (localNegativeNativeCoefficient d K p a j) (localFamilyChart d p v) -
        K (localFamilyChart d p v) (localNegativeNativeCoefficient d K p a j (localFamilyChart d p v)) := by
  obtain ⟨hqi, hq, hrad, hcenter⟩ := localNegativeFrame_chart_data d p
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  have h := exponentialHeatCoefficient_gradient_transport
    (B.fixed p) ((q p).toContinuousLinearEquiv g).symm
    (Metric.ball (0 : Model4) (4 * d.radius)) Metric.isOpen_ball
    (localFamilyChart_center d p).2 hstar A.negativeCovariantDerivative hcov hK
    (realUnitaryCoframe (V := C.negativeCore.Fiber) (F := negativeSpinors) (localNegativeFrame d p)) hq hqi hrad hcenter a hv n
  unfold localNegativeNativeCoefficient
  simp only [Model4, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at h
  convert h using 1 <;> rfl

/-- The uncut Gaussian polynomial of those SAME native coefficients has its
exact terminal-source residual. Cutoff commutators remain part of full F_N. -/
theorem localNegativeNativeCoefficient_gaussian_residual
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (a : negativeSpinors) {v : Model4}
    (hv : v ∈ (localFamilyChart d p).source) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    let e := fun y => jointBranchPhase g hEnorm B ((p : M), y)
    let b := localNegativeNativeCoefficient d K p a
    deriv (fun s => bundleGaussianPolynomial 4 e b N s (localFamilyChart d p v)) t -
      (rawBundleConnLap g A.negativeCovariantDerivative (bundleGaussianPolynomial 4 e b N t)
          (localFamilyChart d p v) -
        K (localFamilyChart d p v) (bundleGaussianPolynomial 4 e b N t (localFamilyChart d p v))) =
      (-((4 * Real.pi * t) ^ ((-4 : ℝ) / 2) * Real.exp (-e (localFamilyChart d p v) / (2 * t))) * t ^ N) •
        (rawBundleConnLap g A.negativeCovariantDerivative (b N) (localFamilyChart d p v) -
          K (localFamilyChart d p v) (b N (localFamilyChart d p v))) := by
  obtain ⟨hqi, hq, hrad, hcenter⟩ := localNegativeFrame_chart_data d p
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  have h := exponentialHeatCoefficient_gaussian_residual
    (B.fixed p) ((q p).toContinuousLinearEquiv g).symm
    (Metric.ball (0 : Model4) (4 * d.radius)) Metric.isOpen_ball
    (localFamilyChart_center d p).2 hstar A.negativeCovariantDerivative hcov hK
    (realUnitaryCoframe (V := C.negativeCore.Fiber) (F := negativeSpinors) (localNegativeFrame d p)) hq hqi hrad hcenter a hv N ht
  unfold localNegativeNativeCoefficient
  simp only [Model4, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat] at h
  convert h using 1
  rfl

#check @localNegativeNativeCoefficient_transport
#print axioms localNegativeNativeCoefficient_transport
#check @localNegativeNativeCoefficient_gaussian_residual
#print axioms localNegativeNativeCoefficient_gaussian_residual

end IndexTheory.SpinCIndex.ProLocalNativeTransportConsumer
