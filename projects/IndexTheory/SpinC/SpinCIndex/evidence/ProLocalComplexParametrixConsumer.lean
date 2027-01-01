import SpinCIndex.evidence.ProLocalComplexCoefficientConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProLocalNativeCoefficientConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer
import IndexTheory.SpinCIndex.ComplexHeatCoefficient
import SpinCIndex.evidence.ProLocalChartConsumer
import SpinCIndex.evidence.ProLocalCoefficientDataConsumer
import IndexTheory.SpinCIndex.ExponentialCoefficientTransport
import IndexTheory.SpinCIndex.TransportCoefficientLocality
import SpinCIndex.evidence.ProFramedSliceConsumer
import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! SAME-chart identification of actual family and native transport coefficients.

Locality compares the unchanged recursions on the real chart target. No new
frame, inverse, normalized density or coefficient is silently substituted. -/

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
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProLocalComplexCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
namespace IndexTheory.SpinCIndex.ProLocalComplexParametrixConsumer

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

/-- Package the ACTUAL finite parametrix as a complex map from the
ORIGINAL source fiber to the original output fiber, using the SAME unitary
source coframe and every unchanged recursive coefficient. -/
theorem exists_localPositiveParametrix_originalComplexMap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (N : ℕ) (t : ℝ) (y : M) :
    ∃ U : C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber y, ∀ ξ,
      U ξ = localPositiveParametrixTime d (fun z => (K z).restrictScalars ℝ)
        N (p, positiveChartCoframe C i p ξ) t y := by
  classical
  choose U hU using fun k => exists_localPositiveCutoffCoefficient_complexMap d hcov hK p k y
  let P : positiveSpinors →L[ℂ] C.positiveCore.Fiber y :=
    (((4 * Real.pi * t)^(-(4 : ℝ)/2)) *
      Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2*t))) •
        ∑ k ∈ Finset.range (N+1), t^k • U k
  refine ⟨P.comp (positiveChartCoframe C i p).toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
  intro ξ
  simp [P, localPositiveParametrixTime, bundleGaussianPolynomial, hU]

#check @exists_localPositiveParametrix_originalComplexMap
#print axioms exists_localPositiveParametrix_originalComplexMap

/-- Package the ACTUAL finite parametrix as a complex map from the
ORIGINAL source fiber to the original output fiber, using the SAME unitary
source coframe and every unchanged recursive coefficient. -/
theorem exists_localNegativeParametrix_originalComplexMap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (N : ℕ) (t : ℝ) (y : M) :
    ∃ U : C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber y, ∀ ξ,
      U ξ = localNegativeParametrixTime d (fun z => (K z).restrictScalars ℝ)
        N (p, negativeChartCoframe C i p ξ) t y := by
  classical
  choose U hU using fun k => exists_localNegativeCutoffCoefficient_complexMap d hcov hK p k y
  let P : negativeSpinors →L[ℂ] C.negativeCore.Fiber y :=
    (((4 * Real.pi * t)^(-(4 : ℝ)/2)) *
      Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2*t))) •
        ∑ k ∈ Finset.range (N+1), t^k • U k
  refine ⟨P.comp (negativeChartCoframe C i p).toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩
  intro ξ
  simp [P, localNegativeParametrixTime, bundleGaussianPolynomial, hU]

#check @exists_localNegativeParametrix_originalComplexMap
#print axioms exists_localNegativeParametrix_originalComplexMap

end IndexTheory.SpinCIndex.ProLocalComplexParametrixConsumer
