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
namespace IndexTheory.SpinCIndex.ProLocalComplexCoefficientConsumer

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

/-- The SAME actual cutoff coefficient is a genuine complex source map
when its supplied potential is genuinely complex. The existing local family
and frame are retained, and its original connection law is derived. -/
theorem exists_localPositiveCutoffCoefficient_complexMap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ) (y : M) :
    ∃ U : positiveSpinors →L[ℂ] C.positiveCore.Fiber y, ∀ ξ,
      U ξ = localPositiveCutoffCoefficient d (fun z => (K z).restrictScalars ℝ)
        (fun _ => ξ) k p y := by
  classical
  by_cases hy : y ∈ (localFamilyChart d p).target
  · obtain ⟨hqi, hq, _, _⟩ := localPositiveFrame_chart_data d p
    have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
      rw [localFamilyChart_source]; exact d.source_star
    obtain ⟨_, hJpos, hJdiff, _, _⟩ :=
      normalizedChartDensity_regular g (localFamilyChart d p) (localFamilyChart_center d p).2
    let U := complexHeatCoefficientInChartCLM g A.positiveCovariantDerivative hcov K hK
      (localFamilyChart d p) hstar hJdiff.contMDiffOn hJpos
      (fun z => (localPositiveFrame d p z).toContinuousLinearEquiv) hq hqi
      (fun c σ _ hσ => originalPositiveConnection_complex_smul A c σ hσ) k y hy
    refine ⟨d.cutoff (p,y) • U, ?_⟩
    intro ξ
    change d.cutoff (p,y) • (U ξ) = _
    have he : U ξ = localPositiveNativeCoefficient d (fun z => (K z).restrictScalars ℝ) p ξ k y := rfl
    rw [he]
    exact localPositiveNativeCoefficient_cutoff_eq d hcov hK p ξ k y
  · have hχ : d.cutoff (p,y) = 0 := by
      by_contra hn
      apply hy
      rw [localFamilyChart_target]
      exact d.cutoff_domain (subset_tsupport _ hn)
    refine ⟨0, ?_⟩
    intro ξ
    simp only [zero_apply, localPositiveCutoffCoefficient, hχ, zero_smul]

#check @exists_localPositiveCutoffCoefficient_complexMap
#print axioms exists_localPositiveCutoffCoefficient_complexMap

/-- The SAME actual cutoff coefficient is a genuine complex source map
when its supplied potential is genuinely complex. The existing local family
and frame are retained, and its original connection law is derived. -/
theorem exists_localNegativeCutoffCoefficient_complexMap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (k : ℕ) (y : M) :
    ∃ U : negativeSpinors →L[ℂ] C.negativeCore.Fiber y, ∀ ξ,
      U ξ = localNegativeCutoffCoefficient d (fun z => (K z).restrictScalars ℝ)
        (fun _ => ξ) k p y := by
  classical
  by_cases hy : y ∈ (localFamilyChart d p).target
  · obtain ⟨hqi, hq, _, _⟩ := localNegativeFrame_chart_data d p
    have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
      rw [localFamilyChart_source]; exact d.source_star
    obtain ⟨_, hJpos, hJdiff, _, _⟩ :=
      normalizedChartDensity_regular g (localFamilyChart d p) (localFamilyChart_center d p).2
    let U := complexHeatCoefficientInChartCLM g A.negativeCovariantDerivative hcov K hK
      (localFamilyChart d p) hstar hJdiff.contMDiffOn hJpos
      (fun z => (localNegativeFrame d p z).toContinuousLinearEquiv) hq hqi
      (fun c σ _ hσ => originalNegativeConnection_complex_smul A c σ hσ) k y hy
    refine ⟨d.cutoff (p,y) • U, ?_⟩
    intro ξ
    change d.cutoff (p,y) • (U ξ) = _
    have he : U ξ = localNegativeNativeCoefficient d (fun z => (K z).restrictScalars ℝ) p ξ k y := rfl
    rw [he]
    exact localNegativeNativeCoefficient_cutoff_eq d hcov hK p ξ k y
  · have hχ : d.cutoff (p,y) = 0 := by
      by_contra hn
      apply hy
      rw [localFamilyChart_target]
      exact d.cutoff_domain (subset_tsupport _ hn)
    refine ⟨0, ?_⟩
    intro ξ
    simp only [zero_apply, localNegativeCutoffCoefficient, hχ, zero_smul]

#check @exists_localNegativeCutoffCoefficient_complexMap
#print axioms exists_localNegativeCutoffCoefficient_complexMap

end IndexTheory.SpinCIndex.ProLocalComplexCoefficientConsumer
