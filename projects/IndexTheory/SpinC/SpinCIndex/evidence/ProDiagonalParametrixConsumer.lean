import SpinCIndex.evidence.ProLocalLeadingCoefficientConsumer
import SpinCIndex.evidence.ProLocalChartConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
/-! Exact diagonal polynomial of the original local parametrix. -/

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
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyGeometryConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
namespace IndexTheory.SpinCIndex.ProDiagonalParametrixConsumer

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

/-- The actual retained branch phase vanishes on its original diagonal.
This follows from the same local inverse and the metric norm formula. -/
theorem localBranchPhase_center (d : OriginalLocalSpinorData g hEnorm q B A i)
    (p : d.centerDomain) : jointBranchPhase g hEnorm B ((p : M), (p : M)) = 0 := by
  have hdiag : ((p : M), (p : M)) ∈ d.outputDomain := by
    have ht := (localFamilyChart d p).map_source (localFamilyChart_center d p).2
    simpa only [(localFamilyChart_center d p).1, localFamilyChart_target, Set.mem_ofPred_eq] using ht
  rw [jointBranchPhase_eq_inverse_norm g hEnorm q B p p (d.output_branch hdiag),
    localInverse_center d p, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]

#check @localBranchPhase_center
#print axioms localBranchPhase_center

private theorem gaussian_power_four (x : ℝ) : x ^ (-(4 : ℝ) / 2) = (x ^ 2)⁻¹ := by
  rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast]
  simp only [zpow_neg, zpow_natCast]

/-- Exact diagonal polynomial, with the original cutoff coefficients and
four-dimensional heat prefactor. No asymptotic or coefficient identification
is assumed. This algebraic identity also makes sense at zero time. -/
theorem localPositiveParametrixTime_diagonal_sum
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (N : ℕ) (p : d.centerDomain) (ξ : positiveSpinors) (t : ℝ) :
    localPositiveParametrixTime d K N (p, ξ) t p =
      ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1),
        t ^ k • localPositiveCutoffCoefficient d K (fun _ => ξ) k p p := by
  simp only [localPositiveParametrixTime, bundleGaussianPolynomial,
    localBranchPhase_center d p, neg_zero, zero_div, Real.exp_zero, mul_one,
    gaussian_power_four]

#check @localPositiveParametrixTime_diagonal_sum
#print axioms localPositiveParametrixTime_diagonal_sum

/-- Exact diagonal polynomial, with the original cutoff coefficients and
four-dimensional heat prefactor. No asymptotic or coefficient identification
is assumed. This algebraic identity also makes sense at zero time. -/
theorem localNegativeParametrixTime_diagonal_sum
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (N : ℕ) (p : d.centerDomain) (ξ : negativeSpinors) (t : ℝ) :
    localNegativeParametrixTime d K N (p, ξ) t p =
      ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1),
        t ^ k • localNegativeCutoffCoefficient d K (fun _ => ξ) k p p := by
  simp only [localNegativeParametrixTime, bundleGaussianPolynomial,
    localBranchPhase_center d p, neg_zero, zero_div, Real.exp_zero, mul_one,
    gaussian_power_four]

#check @localNegativeParametrixTime_diagonal_sum
#print axioms localNegativeParametrixTime_diagonal_sum

end IndexTheory.SpinCIndex.ProDiagonalParametrixConsumer
