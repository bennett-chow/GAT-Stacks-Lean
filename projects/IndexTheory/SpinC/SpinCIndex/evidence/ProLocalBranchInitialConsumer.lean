import SpinCIndex.evidence.ProSupportedBranchGaussianConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProLocalBranchGeometryConsumer
import SpinCIndex.evidence.ProLocalLeadingCoefficientConsumer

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
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalBranchGeometryConsumer
open IndexTheory.SpinCIndex.ProSupportedBranchGaussianConsumer
namespace IndexTheory.SpinCIndex.ProLocalBranchInitialConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [T2Space (TangentBundle I M)]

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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The SAME actual parametrix has its static branch-Gaussian initial value
under every continuous kernel row on original smooth spinors. The row is applied
to actual globally smooth cutoff coefficients; the branch phase, original volume,
leading source identification and heat normalization are unchanged. No endpoint
limit, canonical-overlap hypothesis or second copy of the cutoff is assumed. -/
theorem localPositiveParametrixTime_static_initial
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain) (ξ : positiveSpinors)
    (row : ∀ y, C.positiveCore.Fiber y →L[ℝ] V)
    (hrow : ∀ s : PositiveSmoothL2 C g,
      Continuous (fun y => row y (toSection I (riemannianVolumeMeasure I M g) s y))) :
    Tendsto (fun t : ℝ => ∫ y, row y (localPositiveParametrixTime d K N (p, ξ) t y)
      ∂riemannianVolumeMeasure I M g) (𝓝[>] 0)
      (𝓝 (row p ((positiveChartCoframe C i p).symm ξ))) := by
  let β (k : ℕ) : PositiveSmoothL2 C g :=
    ⟨localPositiveCutoffCoefficient d K (fun _ => ξ) k p,
      (localPositiveCutoffCoefficient_source_smooth d hcov hK k).comp
        ((contMDiff_const (c := (p, ξ))).prodMk contMDiff_id)⟩
  have hβ (k : ℕ) (y : M) :
      toSection I (riemannianVolumeMeasure I M g) (β k) y =
        localPositiveCutoffCoefficient d K (fun _ => ξ) k p y := rfl
  have hlim := tendsto_integral_supported_branch_gaussian_polynomial
    (B.fixed p) (localBranch_zero_mem d p) N (fun y => d.cutoff (p, y))
    (HasCompactSupport.of_compactSpace _) (by rw [localCutoff_center d p]; exact one_ne_zero)
    (localCutoff_branch_support d p)
    (fun k y => row y (toSection I (riemannianVolumeMeasure I M g) (β k) y))
    (fun k _ => hrow (β k)) (fun k _ y hy => by simp only [hβ, localPositiveCutoffCoefficient, hy, zero_smul, map_zero])
  have hcenter : row p (toSection I (riemannianVolumeMeasure I M g) (β 0) p) =
      row p ((positiveChartCoframe C i p).symm ξ) := by
    rw [hβ, localPositiveCutoffCoefficient_zero_center]
  rw [hcenter] at hlim
  convert hlim using 1
  funext t
  apply integral_congr_ae
  filter_upwards with y
  simp only [localPositiveParametrixTime, bundleGaussianPolynomial, map_smul,
    map_sum, hβ, jointBranchPhase, Model4, finrank_euclideanSpace_fin, Nat.cast_ofNat]

#check @localPositiveParametrixTime_static_initial
#print axioms localPositiveParametrixTime_static_initial

/-- The SAME actual parametrix has its static branch-Gaussian initial value
under every continuous kernel row on original smooth spinors. The row is applied
to actual globally smooth cutoff coefficients; the branch phase, original volume,
leading source identification and heat normalization are unchanged. No endpoint
limit, canonical-overlap hypothesis or second copy of the cutoff is assumed. -/
theorem localNegativeParametrixTime_static_initial
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain) (ξ : negativeSpinors)
    (row : ∀ y, C.negativeCore.Fiber y →L[ℝ] V)
    (hrow : ∀ s : NegativeSmoothL2 C g,
      Continuous (fun y => row y (toSection I (riemannianVolumeMeasure I M g) s y))) :
    Tendsto (fun t : ℝ => ∫ y, row y (localNegativeParametrixTime d K N (p, ξ) t y)
      ∂riemannianVolumeMeasure I M g) (𝓝[>] 0)
      (𝓝 (row p ((negativeChartCoframe C i p).symm ξ))) := by
  let β (k : ℕ) : NegativeSmoothL2 C g :=
    ⟨localNegativeCutoffCoefficient d K (fun _ => ξ) k p,
      (localNegativeCutoffCoefficient_source_smooth d hcov hK k).comp
        ((contMDiff_const (c := (p, ξ))).prodMk contMDiff_id)⟩
  have hβ (k : ℕ) (y : M) :
      toSection I (riemannianVolumeMeasure I M g) (β k) y =
        localNegativeCutoffCoefficient d K (fun _ => ξ) k p y := rfl
  have hlim := tendsto_integral_supported_branch_gaussian_polynomial
    (B.fixed p) (localBranch_zero_mem d p) N (fun y => d.cutoff (p, y))
    (HasCompactSupport.of_compactSpace _) (by rw [localCutoff_center d p]; exact one_ne_zero)
    (localCutoff_branch_support d p)
    (fun k y => row y (toSection I (riemannianVolumeMeasure I M g) (β k) y))
    (fun k _ => hrow (β k)) (fun k _ y hy => by simp only [hβ, localNegativeCutoffCoefficient, hy, zero_smul, map_zero])
  have hcenter : row p (toSection I (riemannianVolumeMeasure I M g) (β 0) p) =
      row p ((negativeChartCoframe C i p).symm ξ) := by
    rw [hβ, localNegativeCutoffCoefficient_zero_center]
  rw [hcenter] at hlim
  convert hlim using 1
  funext t
  apply integral_congr_ae
  filter_upwards with y
  simp only [localNegativeParametrixTime, bundleGaussianPolynomial, map_smul,
    map_sum, hβ, jointBranchPhase, Model4, finrank_euclideanSpace_fin, Nat.cast_ofNat]

#check @localNegativeParametrixTime_static_initial
#print axioms localNegativeParametrixTime_static_initial

end IndexTheory.SpinCIndex.ProLocalBranchInitialConsumer
