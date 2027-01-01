import SpinCIndex.evidence.ProLocalLeadingCoefficientConsumer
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
open IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer
namespace IndexTheory.SpinCIndex.ProLocalModelCoefficientConsumer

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

/-- The SAME native recursive complex coefficient in the retained original
radial model coframe. This definition does not prescribe a curvature formula. -/
def localPositiveModelCoefficient
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ) (y : M) : positiveSpinors →L[ℂ] positiveSpinors := by
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  let hJ := normalizedChartDensity_regular g (localFamilyChart d p) (localFamilyChart_center d p).2
  let hf := localPositiveFrame_chart_data d p
  exact complexHeatCoefficientInChartModel g A.positiveCovariantDerivative hcov K hK
    (localFamilyChart d p) hstar hJ.2.2.1.contMDiffOn hJ.2.1
    (fun z => (localPositiveFrame d p z).toContinuousLinearEquiv) hf.2.1 hf.1
    (fun c σ _ hσ => originalPositiveConnection_complex_smul A c σ hσ) k y

/-- Every model coefficient value is the actual original native recursion
followed by the SAME radial output coframe, on its exact chart target. -/
theorem localPositiveModelCoefficient_apply
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ) (y : M)
    (hy : y ∈ (localFamilyChart d p).target) (ξ : positiveSpinors) :
    localPositiveModelCoefficient d hcov hK p k y ξ =
      localPositiveFrame d p y (localPositiveNativeCoefficient d
        (fun z => (K z).restrictScalars ℝ) p ξ k y) := by
  unfold localPositiveModelCoefficient
  exact complexHeatCoefficientInChartModel_apply _ _ _ _ _ _ _ _ _ _ _ _ _ k y hy ξ

/-- Exact original source values identify the diagonal field with the native
model coefficient by its actual center conjugation. No cutoff or frame is
silently replaced and this holds at every recursive order. -/
theorem localPositiveModelCoefficient_center_conjugation
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ)
    (U : C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber p)
    (hU : ∀ η, U η = localPositiveCutoffCoefficient d
      (fun z => (K z).restrictScalars ℝ)
      (fun _ => positiveChartCoframe C i p η) k p p) :
    localPositiveModelCoefficient d hcov hK p k p =
      (localPositiveFrame d p p).toContinuousLinearEquiv.conjContinuousAlgEquiv U := by
  have hp : (p : M) ∈ (localFamilyChart d p).target := by
    rw [← (localFamilyChart_center d p).1]
    exact (localFamilyChart d p).map_source (localFamilyChart_center d p).2
  apply ContinuousLinearMap.ext
  intro ξ
  rw [localPositiveModelCoefficient_apply d hcov hK p k p hp]
  change localPositiveFrame d p p (localPositiveNativeCoefficient d
      (fun z => (K z).restrictScalars ℝ) p ξ k p) =
    localPositiveFrame d p p (U ((localPositiveFrame d p p).symm ξ))
  rw [hU, (localPositiveFrame_source_identification d p ξ).1]
  simp only [(positiveChartCoframe C i p).apply_symm_apply]
  have he := localPositiveNativeCoefficient_cutoff_eq d hcov hK p ξ k p
  rw [localCutoff_center, one_smul] at he
  exact congrArg (localPositiveFrame d p p) he

/-- The ordinary COMPLEX trace of the same original diagonal coefficient is
exactly the model trace used by the recursive U2 curvature calculation. -/
theorem localPositiveModelCoefficient_center_trace
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ)
    (U : C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber p)
    (hU : ∀ η, U η = localPositiveCutoffCoefficient d
      (fun z => (K z).restrictScalars ℝ)
      (fun _ => positiveChartCoframe C i p η) k p p) :
    ContinuousLinearMap.finiteComplexTrace (F := positiveSpinors) (localPositiveModelCoefficient d hcov hK p k p) =
      ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber p) U := by
  rw [localPositiveModelCoefficient_center_conjugation d hcov hK p k U hU]
  exact LinearMap.trace_conj' U.toLinearMap (localPositiveFrame d p p).toLinearEquiv

#check @localPositiveModelCoefficient
#print axioms localPositiveModelCoefficient
#check @localPositiveModelCoefficient_apply
#print axioms localPositiveModelCoefficient_apply
#check @localPositiveModelCoefficient_center_conjugation
#print axioms localPositiveModelCoefficient_center_conjugation
#check @localPositiveModelCoefficient_center_trace
#print axioms localPositiveModelCoefficient_center_trace

/-- The SAME native recursive complex coefficient in the retained original
radial model coframe. This definition does not prescribe a curvature formula. -/
def localNegativeModelCoefficient
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ) (y : M) : negativeSpinors →L[ℂ] negativeSpinors := by
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  let hJ := normalizedChartDensity_regular g (localFamilyChart d p) (localFamilyChart_center d p).2
  let hf := localNegativeFrame_chart_data d p
  exact complexHeatCoefficientInChartModel g A.negativeCovariantDerivative hcov K hK
    (localFamilyChart d p) hstar hJ.2.2.1.contMDiffOn hJ.2.1
    (fun z => (localNegativeFrame d p z).toContinuousLinearEquiv) hf.2.1 hf.1
    (fun c σ _ hσ => originalNegativeConnection_complex_smul A c σ hσ) k y

/-- Every model coefficient value is the actual original native recursion
followed by the SAME radial output coframe, on its exact chart target. -/
theorem localNegativeModelCoefficient_apply
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ) (y : M)
    (hy : y ∈ (localFamilyChart d p).target) (ξ : negativeSpinors) :
    localNegativeModelCoefficient d hcov hK p k y ξ =
      localNegativeFrame d p y (localNegativeNativeCoefficient d
        (fun z => (K z).restrictScalars ℝ) p ξ k y) := by
  unfold localNegativeModelCoefficient
  exact complexHeatCoefficientInChartModel_apply _ _ _ _ _ _ _ _ _ _ _ _ _ k y hy ξ

/-- Exact original source values identify the diagonal field with the native
model coefficient by its actual center conjugation. No cutoff or frame is
silently replaced and this holds at every recursive order. -/
theorem localNegativeModelCoefficient_center_conjugation
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ)
    (U : C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber p)
    (hU : ∀ η, U η = localNegativeCutoffCoefficient d
      (fun z => (K z).restrictScalars ℝ)
      (fun _ => negativeChartCoframe C i p η) k p p) :
    localNegativeModelCoefficient d hcov hK p k p =
      (localNegativeFrame d p p).toContinuousLinearEquiv.conjContinuousAlgEquiv U := by
  have hp : (p : M) ∈ (localFamilyChart d p).target := by
    rw [← (localFamilyChart_center d p).1]
    exact (localFamilyChart d p).map_source (localFamilyChart_center d p).2
  apply ContinuousLinearMap.ext
  intro ξ
  rw [localNegativeModelCoefficient_apply d hcov hK p k p hp]
  change localNegativeFrame d p p (localNegativeNativeCoefficient d
      (fun z => (K z).restrictScalars ℝ) p ξ k p) =
    localNegativeFrame d p p (U ((localNegativeFrame d p p).symm ξ))
  rw [hU, (localNegativeFrame_source_identification d p ξ).1]
  simp only [(negativeChartCoframe C i p).apply_symm_apply]
  have he := localNegativeNativeCoefficient_cutoff_eq d hcov hK p ξ k p
  rw [localCutoff_center, one_smul] at he
  exact congrArg (localNegativeFrame d p p) he

/-- The ordinary COMPLEX trace of the same original diagonal coefficient is
exactly the model trace used by the recursive U2 curvature calculation. -/
theorem localNegativeModelCoefficient_center_trace
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ)
    (U : C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber p)
    (hU : ∀ η, U η = localNegativeCutoffCoefficient d
      (fun z => (K z).restrictScalars ℝ)
      (fun _ => negativeChartCoframe C i p η) k p p) :
    ContinuousLinearMap.finiteComplexTrace (F := negativeSpinors) (localNegativeModelCoefficient d hcov hK p k p) =
      ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber p) U := by
  rw [localNegativeModelCoefficient_center_conjugation d hcov hK p k U hU]
  exact LinearMap.trace_conj' U.toLinearMap (localNegativeFrame d p p).toLinearEquiv

#check @localNegativeModelCoefficient
#print axioms localNegativeModelCoefficient
#check @localNegativeModelCoefficient_apply
#print axioms localNegativeModelCoefficient_apply
#check @localNegativeModelCoefficient_center_conjugation
#print axioms localNegativeModelCoefficient_center_conjugation
#check @localNegativeModelCoefficient_center_trace
#print axioms localNegativeModelCoefficient_center_trace

end IndexTheory.SpinCIndex.ProLocalModelCoefficientConsumer
