import SpinCIndex.evidence.ProSupportedGaussianBoundConsumer
import SpinCIndex.evidence.ProLocalCommutatorAmplitudeConsumer
import SpinCIndex.evidence.ProLocalPhaseAmplitudeConsumer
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
open Filter DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
open IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProGaussianBoundsConsumer
open IndexTheory.SpinCIndex.ProBundleSupportConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProCompactSourceTimeConsumer
open IndexTheory.SpinCIndex.ProSupportedGaussianBoundConsumer
open IndexTheory.SpinCIndex.ProLocalTerminalAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalCommutatorAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalPhaseAmplitudeConsumer
namespace IndexTheory.SpinCIndex.ProAmplitudeGaussianBoundConsumer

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

/-- Compact uniform Gaussian bounds for this SAME actual residual amplitude,
all original source vectors in the unit ball, all outputs and 0<t<=1. -/
theorem localPositiveTerminalGaussian_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ r,
      ‖t ^ (2 * j) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localPositiveTerminalAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) := by
  refine localPositiveSupportedGaussian_bound d hcov hK
    (localPositiveTerminalAmplitude d K k) (localPositiveTerminalAmplitude_smooth d hcov hK k) ?_ hKc r
  intro p ξ y hy
  have hχ : d.cutoff (p, y) = 0 := image_eq_zero_of_notMem_tsupport hy
  simp only [localPositiveTerminalAmplitude, hχ, zero_smul]

#check @localPositiveTerminalGaussian_bound
#print axioms localPositiveTerminalGaussian_bound

/-- Compact uniform Gaussian bounds for this SAME actual residual amplitude,
all original source vectors in the unit ball, all outputs and 0<t<=1. -/
theorem localPositiveCutoffCommutatorGaussian_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ r,
      ‖t ^ (2 * j) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localPositiveCutoffCommutatorAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) := by
  refine localPositiveSupportedGaussian_bound d hcov hK
    (localPositiveCutoffCommutatorAmplitude d K k) (localPositiveCutoffCommutatorAmplitude_smooth d hcov hK k) ?_ hKc r
  intro p ξ y hy
  have hd := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
    (family_cutoff_slice_eventually_zero d.cutoff hy)
  simp only [localPositiveCutoffCommutatorAmplitude, hd.1, hd.2, map_zero,
    smul_zero, zero_smul, sub_zero]

#check @localPositiveCutoffCommutatorGaussian_bound
#print axioms localPositiveCutoffCommutatorGaussian_bound

/-- Compact uniform Gaussian bounds for this SAME actual residual amplitude,
all original source vectors in the unit ball, all outputs and 0<t<=1. -/
theorem localPositivePhaseGaussian_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ r,
      ‖t ^ (2 * j) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localPositivePhaseAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) := by
  refine localPositiveSupportedGaussian_bound d hcov hK
    (localPositivePhaseAmplitude d K k) (localPositivePhaseAmplitude_smooth d hcov hK k) ?_ hKc r
  intro p ξ y hy
  have hd := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
    (family_cutoff_slice_eventually_zero d.cutoff hy)
  simp only [localPositivePhaseAmplitude, hd.2, map_zero, zero_smul]

#check @localPositivePhaseGaussian_bound
#print axioms localPositivePhaseGaussian_bound

/-- Compact uniform Gaussian bounds for this SAME actual residual amplitude,
all original source vectors in the unit ball, all outputs and 0<t<=1. -/
theorem localNegativeTerminalGaussian_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ r,
      ‖t ^ (2 * j) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localNegativeTerminalAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) := by
  refine localNegativeSupportedGaussian_bound d hcov hK
    (localNegativeTerminalAmplitude d K k) (localNegativeTerminalAmplitude_smooth d hcov hK k) ?_ hKc r
  intro p ξ y hy
  have hχ : d.cutoff (p, y) = 0 := image_eq_zero_of_notMem_tsupport hy
  simp only [localNegativeTerminalAmplitude, hχ, zero_smul]

#check @localNegativeTerminalGaussian_bound
#print axioms localNegativeTerminalGaussian_bound

/-- Compact uniform Gaussian bounds for this SAME actual residual amplitude,
all original source vectors in the unit ball, all outputs and 0<t<=1. -/
theorem localNegativeCutoffCommutatorGaussian_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ r,
      ‖t ^ (2 * j) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localNegativeCutoffCommutatorAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) := by
  refine localNegativeSupportedGaussian_bound d hcov hK
    (localNegativeCutoffCommutatorAmplitude d K k) (localNegativeCutoffCommutatorAmplitude_smooth d hcov hK k) ?_ hKc r
  intro p ξ y hy
  have hd := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
    (family_cutoff_slice_eventually_zero d.cutoff hy)
  simp only [localNegativeCutoffCommutatorAmplitude, hd.1, hd.2, map_zero,
    smul_zero, zero_smul, sub_zero]

#check @localNegativeCutoffCommutatorGaussian_bound
#print axioms localNegativeCutoffCommutatorGaussian_bound

/-- Compact uniform Gaussian bounds for this SAME actual residual amplitude,
all original source vectors in the unit ball, all outputs and 0<t<=1. -/
theorem localNegativePhaseGaussian_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k r : ℕ) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ r,
      ‖t ^ (2 * j) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localNegativePhaseAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) := by
  refine localNegativeSupportedGaussian_bound d hcov hK
    (localNegativePhaseAmplitude d K k) (localNegativePhaseAmplitude_smooth d hcov hK k) ?_ hKc r
  intro p ξ y hy
  have hd := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
    (family_cutoff_slice_eventually_zero d.cutoff hy)
  simp only [localNegativePhaseAmplitude, hd.2, map_zero, zero_smul]

#check @localNegativePhaseGaussian_bound
#print axioms localNegativePhaseGaussian_bound

end IndexTheory.SpinCIndex.ProAmplitudeGaussianBoundConsumer
