import SpinCIndex.evidence.ProLocalComplexCoefficientConsumer
import SpinCIndex.evidence.ProLocalDiagonalColumnConsumer
import IndexTheory.SpinCIndex.FiberKernelTrace
import IndexTheory.SpinCIndex.ComplexOperatorRegularity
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
open IndexTheory.SpinCIndex.ProLocalDiagonalColumnConsumer
namespace IndexTheory.SpinCIndex.ProLocalDiagonalTraceConsumer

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

local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y

/-- The genuine original diagonal coefficient has a smooth COMPLEX trace.
Every source value is the SAME actual cutoff coefficient. Smoothness follows
from the jointly smooth diagonal columns in the retained local frame; trace
invariance removes that frame without changing either original fiber. -/
theorem exists_localPositiveDiagonalCoefficient_trace_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (k : ℕ) :
    ∃ U : ∀ p : d.centerDomain, C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber p,
      (∀ p η, U p η = localPositiveCutoffCoefficient d
        (fun y => (K y).restrictScalars ℝ) (fun _ => positiveChartCoframe C i p η) k p p) ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun p : d.centerDomain => ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber p) (U p)) := by
  classical
  choose V hV using fun p : d.centerDomain =>
    exists_localPositiveCutoffCoefficient_complexMap d hcov hK p k p
  let U (p : d.centerDomain) : C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber p :=
    (V p).comp (positiveChartCoframe C i p).toContinuousLinearEquiv.toContinuousLinearMap
  have hU (p : d.centerDomain) (η : C.positiveCore.Fiber p) : U p η =
      localPositiveCutoffCoefficient d (fun y => (K y).restrictScalars ℝ)
        (fun _ => positiveChartCoframe C i p η) k p p := hV p _
  let T (p : d.centerDomain) : positiveSpinors →L[ℂ] positiveSpinors :=
    (localPositiveFrame d p p).toContinuousLinearEquiv.conjContinuousAlgEquiv (U p)
  have hT (p : d.centerDomain) (ξ : positiveSpinors) : T p ξ =
      localPositiveFrame d p p (localPositiveCutoffCoefficient d
        (fun y => (K y).restrictScalars ℝ) (fun _ => ξ) k p p) := by
    change localPositiveFrame d p p (U p ((localPositiveFrame d p p).symm ξ)) = _
    rw [hU, (localPositiveFrame_source_identification d p ξ).1]
    simp only [(positiveChartCoframe C i p).apply_symm_apply]
  have hTs : ContMDiff I 𝓘(ℝ, positiveSpinors →L[ℂ] positiveSpinors) ∞ T := by
    apply contMDiffOn_univ.mp
    apply contMDiffOn_complex_clm_of_pointwise
    intro ξ
    simpa only [hT] using
      (localPositiveCutoffCoefficient_diagonal_model_smooth d hcov hK k ξ).contMDiffOn
  have htrace (p : d.centerDomain) :
      ContinuousLinearMap.finiteComplexTrace (F := positiveSpinors) (T p) = ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber p) (U p) := by
    exact LinearMap.trace_conj' (U p).toLinearMap (localPositiveFrame d p p).toLinearEquiv
  refine ⟨U, hU, ?_⟩
  have hs := ((ContinuousLinearMap.finiteComplexTrace (F := positiveSpinors)).restrictScalars ℝ).contDiff.contMDiff.comp hTs
  change ContMDiff I 𝓘(ℝ, ℂ) ∞
    (fun p : d.centerDomain => ContinuousLinearMap.finiteComplexTrace (F := positiveSpinors) (T p)) at hs
  simpa only [htrace] using hs

#check @exists_localPositiveDiagonalCoefficient_trace_smooth
#print axioms exists_localPositiveDiagonalCoefficient_trace_smooth

/-- The genuine original diagonal coefficient has a smooth COMPLEX trace.
Every source value is the SAME actual cutoff coefficient. Smoothness follows
from the jointly smooth diagonal columns in the retained local frame; trace
invariance removes that frame without changing either original fiber. -/
theorem exists_localNegativeDiagonalCoefficient_trace_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (k : ℕ) :
    ∃ U : ∀ p : d.centerDomain, C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber p,
      (∀ p η, U p η = localNegativeCutoffCoefficient d
        (fun y => (K y).restrictScalars ℝ) (fun _ => negativeChartCoframe C i p η) k p p) ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun p : d.centerDomain => ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber p) (U p)) := by
  classical
  choose V hV using fun p : d.centerDomain =>
    exists_localNegativeCutoffCoefficient_complexMap d hcov hK p k p
  let U (p : d.centerDomain) : C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber p :=
    (V p).comp (negativeChartCoframe C i p).toContinuousLinearEquiv.toContinuousLinearMap
  have hU (p : d.centerDomain) (η : C.negativeCore.Fiber p) : U p η =
      localNegativeCutoffCoefficient d (fun y => (K y).restrictScalars ℝ)
        (fun _ => negativeChartCoframe C i p η) k p p := hV p _
  let T (p : d.centerDomain) : negativeSpinors →L[ℂ] negativeSpinors :=
    (localNegativeFrame d p p).toContinuousLinearEquiv.conjContinuousAlgEquiv (U p)
  have hT (p : d.centerDomain) (ξ : negativeSpinors) : T p ξ =
      localNegativeFrame d p p (localNegativeCutoffCoefficient d
        (fun y => (K y).restrictScalars ℝ) (fun _ => ξ) k p p) := by
    change localNegativeFrame d p p (U p ((localNegativeFrame d p p).symm ξ)) = _
    rw [hU, (localNegativeFrame_source_identification d p ξ).1]
    simp only [(negativeChartCoframe C i p).apply_symm_apply]
  have hTs : ContMDiff I 𝓘(ℝ, negativeSpinors →L[ℂ] negativeSpinors) ∞ T := by
    apply contMDiffOn_univ.mp
    apply contMDiffOn_complex_clm_of_pointwise
    intro ξ
    simpa only [hT] using
      (localNegativeCutoffCoefficient_diagonal_model_smooth d hcov hK k ξ).contMDiffOn
  have htrace (p : d.centerDomain) :
      ContinuousLinearMap.finiteComplexTrace (F := negativeSpinors) (T p) = ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber p) (U p) := by
    exact LinearMap.trace_conj' (U p).toLinearMap (localNegativeFrame d p p).toLinearEquiv
  refine ⟨U, hU, ?_⟩
  have hs := ((ContinuousLinearMap.finiteComplexTrace (F := negativeSpinors)).restrictScalars ℝ).contDiff.contMDiff.comp hTs
  change ContMDiff I 𝓘(ℝ, ℂ) ∞
    (fun p : d.centerDomain => ContinuousLinearMap.finiteComplexTrace (F := negativeSpinors) (T p)) at hs
  simpa only [htrace] using hs

#check @exists_localNegativeDiagonalCoefficient_trace_smooth
#print axioms exists_localNegativeDiagonalCoefficient_trace_smooth

end IndexTheory.SpinCIndex.ProLocalDiagonalTraceConsumer
