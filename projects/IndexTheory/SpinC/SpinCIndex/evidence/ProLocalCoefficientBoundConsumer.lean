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
namespace IndexTheory.SpinCIndex.ProLocalCoefficientBoundConsumer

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

/-- The actual cutoff coefficient is uniformly bounded on compact centers,
the original source unit ball and ALL outputs. Evaluate the proved Gaussian
estimate at time one and cancel its strictly positive scalar. -/
theorem localPositiveCutoffCoefficient_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k : ℕ) :
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 → ∀ y : M,
      ‖localPositiveCutoffCoefficient d K (fun _ => ξ) k p y‖ ≤ Cb := by
  obtain ⟨Cb, hCb, hb⟩ := localPositiveCutoffGaussian_bound d hcov hK hKc k 0
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ y
  have hb1 := hb p hp ξ hξ 1 (by norm_num) (by norm_num) y 0 (by omega)
  simp only [mul_zero, pow_zero, one_smul, Function.iterate_zero, id_eq,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb1
  exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp (by simpa only [mul_comm] using hb1)

#check @localPositiveCutoffCoefficient_bound
#print axioms localPositiveCutoffCoefficient_bound

/-- The actual cutoff coefficient is uniformly bounded on compact centers,
the original source unit ball and ALL outputs. Evaluate the proved Gaussian
estimate at time one and cancel its strictly positive scalar. -/
theorem localNegativeCutoffCoefficient_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k : ℕ) :
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 → ∀ y : M,
      ‖localNegativeCutoffCoefficient d K (fun _ => ξ) k p y‖ ≤ Cb := by
  obtain ⟨Cb, hCb, hb⟩ := localNegativeCutoffGaussian_bound d hcov hK hKc k 0
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ y
  have hb1 := hb p hp ξ hξ 1 (by norm_num) (by norm_num) y 0 (by omega)
  simp only [mul_zero, pow_zero, one_smul, Function.iterate_zero, id_eq,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hb1
  exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp (by simpa only [mul_comm] using hb1)

#check @localNegativeCutoffCoefficient_bound
#print axioms localNegativeCutoffCoefficient_bound

end IndexTheory.SpinCIndex.ProLocalCoefficientBoundConsumer
