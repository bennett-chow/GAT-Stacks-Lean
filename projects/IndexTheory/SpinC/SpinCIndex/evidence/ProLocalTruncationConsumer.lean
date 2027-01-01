import SpinCIndex.evidence.ProLocalCoefficientBoundConsumer
import SpinCIndex.evidence.ProGaussianTruncationConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import IndexTheory.SpinCIndex.ExponentialPhase
import SpinCIndex.evidence.ProLocalGaussianBoundConsumer
import SpinCIndex.evidence.ProLocalSourceParameterConsumer
import SpinCIndex.evidence.ProLocalCompactGeometryConsumer
import SpinCIndex.evidence.ProGaussianBoundsConsumer
import SpinCIndex.evidence.ProBundleSupportConsumer
import SpinCIndex.evidence.ProCompactSourceTimeConsumer

/-! Compact uniform Gaussian bounds for the actual retained local coefficients. -/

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
open IndexTheory.SpinCIndex.ProGaussianBoundsConsumer
open IndexTheory.SpinCIndex.ProBundleSupportConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProCompactSourceTimeConsumer
open IndexTheory.SpinCIndex.ProLocalGaussianBoundConsumer
open IndexTheory.SpinCIndex.ProLocalCoefficientBoundConsumer
open IndexTheory.SpinCIndex.ProGaussianTruncationConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
namespace IndexTheory.SpinCIndex.ProLocalTruncationConsumer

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

/-- Absorb actual coefficients a3,...,a6 with ONE constant chosen before
center, original source, positive time and output. The SAME retained family,
cutoff, phase and recurrence define both polynomial truncations. -/
theorem localPositiveParametrix_six_sub_two_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) :
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y : M,
      ‖localPositiveParametrixTime d K 6 (p, ξ) t y -
        localPositiveParametrixTime d K 2 (p, ξ) t y‖ ≤ Cb * t := by
  classical
  choose Cb hCb hb using fun k : ℕ => localPositiveCutoffCoefficient_bound d hcov hK hKc k
  let Cs := ∑ k ∈ Finset.range 7, Cb k
  have hCs : 0 ≤ Cs := Finset.sum_nonneg (fun k _ => hCb k)
  refine ⟨4 * ((4 * Real.pi)^2)⁻¹ * Cs, by positivity, ?_⟩
  intro p hp ξ hξ t ht ht1 y
  apply bundleGaussianPolynomial_six_sub_two_bound _ _ y
    (IndexTheory.SpinCIndex.branchEnergy_nonneg (B.fixed p) y) hCs _ ht ht1
  intro k _ hk6
  exact (hb k p hp ξ hξ y).trans
    (Finset.single_le_sum (fun a _ => hCb a) (Finset.mem_range.mpr (by omega)))

#check @localPositiveParametrix_six_sub_two_bound
#print axioms localPositiveParametrix_six_sub_two_bound

/-- Absorb actual coefficients a3,...,a6 with ONE constant chosen before
center, original source, positive time and output. The SAME retained family,
cutoff, phase and recurrence define both polynomial truncations. -/
theorem localNegativeParametrix_six_sub_two_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) :
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y : M,
      ‖localNegativeParametrixTime d K 6 (p, ξ) t y -
        localNegativeParametrixTime d K 2 (p, ξ) t y‖ ≤ Cb * t := by
  classical
  choose Cb hCb hb using fun k : ℕ => localNegativeCutoffCoefficient_bound d hcov hK hKc k
  let Cs := ∑ k ∈ Finset.range 7, Cb k
  have hCs : 0 ≤ Cs := Finset.sum_nonneg (fun k _ => hCb k)
  refine ⟨4 * ((4 * Real.pi)^2)⁻¹ * Cs, by positivity, ?_⟩
  intro p hp ξ hξ t ht ht1 y
  apply bundleGaussianPolynomial_six_sub_two_bound _ _ y
    (IndexTheory.SpinCIndex.branchEnergy_nonneg (B.fixed p) y) hCs _ ht ht1
  intro k _ hk6
  exact (hb k p hp ξ hξ y).trans
    (Finset.single_le_sum (fun a _ => hCb a) (Finset.mem_range.mpr (by omega)))

#check @localNegativeParametrix_six_sub_two_bound
#print axioms localNegativeParametrix_six_sub_two_bound

end IndexTheory.SpinCIndex.ProLocalTruncationConsumer
