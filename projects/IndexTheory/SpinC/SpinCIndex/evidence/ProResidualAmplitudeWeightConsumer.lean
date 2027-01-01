import SpinCIndex.evidence.ProAmplitudeGaussianBoundConsumer
import SpinCIndex.evidence.ProRescaledAmplitudeNormConsumer
import SpinCIndex.evidence.ProWeightedBundleSupportConsumer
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
open IndexTheory.SpinCIndex.ProAmplitudeGaussianBoundConsumer
open IndexTheory.SpinCIndex.ProRescaledAmplitudeNormConsumer
open IndexTheory.SpinCIndex.ProWeightedBundleSupportConsumer
namespace IndexTheory.SpinCIndex.ProResidualAmplitudeWeightConsumer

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

/-- The actual amplitude with its residual time weight has uniform powers
4,2,0 after zero, one or two raw spatial iterates. This is a component estimate;
finite residual assembly and the original closed-square comparison are separate. -/
theorem localPositiveTerminalResidualWeight_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc)  :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ 2,
      ‖t ^ 4 • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localPositiveTerminalAmplitude d K 6 (p, ξ) x)) y‖ ≤
        Cb * t ^ (4 - 2 * j) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
  obtain ⟨Cb, hCb, hb⟩ := localPositiveTerminalGaussian_bound d hcov hK hKc 6 2
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ t ht ht1 y j hj
  let x := ((L^[j]) (fun y =>
    Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) •
      localPositiveTerminalAmplitude d K 6 (p, ξ) y)) y
  by_cases hx : x = 0
  · change ‖_ • x‖ ≤ _
    rw [hx, smul_zero, norm_zero]
    positivity
  · have hm : ((p, ξ), y) ∈ tsupport (fun z : (d.centerDomain × positiveSpinors) × M =>
        ‖((L^[j]) (fun y =>
          Real.exp (-jointBranchPhase g hEnorm B ((z.1.1 : M), y) / (2 * t)) •
            localPositiveTerminalAmplitude d K 6 z.1 y)) z.2‖) :=
      subset_tsupport _ (norm_ne_zero_iff.mpr hx)
    have hs := iterate_weighted_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
      (localPositiveTerminalAmplitude d K 6)
      (fun p y => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t))) j hm
    have hcut := localPositiveTerminalAmplitude_iterate_tsupport_subset d hcov K 6 0 hs
    have he := localFamily_phase_nonneg d (d.cutoff_domain hcut)
    exact rescaled_gaussian_terminal_norm_bound he ht hCb x j hj
      (hb p hp ξ hξ t ht ht1 y j hj)

#check @localPositiveTerminalResidualWeight_bound
#print axioms localPositiveTerminalResidualWeight_bound

/-- The actual amplitude with its residual time weight has uniform powers
4,2,0 after zero, one or two raw spatial iterates. This is a component estimate;
finite residual assembly and the original closed-square comparison are separate. -/
theorem localPositiveCutoffCommutatorResidualWeight_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k : ℕ) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ 2,
      ‖(t ^ k * (t⁻¹) ^ 2) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localPositiveCutoffCommutatorAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * t ^ (4 - 2 * j) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
  obtain ⟨Cb, hCb, hb⟩ := localPositiveCutoffCommutatorGaussian_bound d hcov hK hKc k 2
  have hc : 0 < d.radius ^ 2 / 2 := div_pos (pow_pos d.radius_pos 2) (by norm_num)
  refine ⟨Cb * ((Nat.factorial 7 : ℝ) / ((d.radius ^ 2 / 2) / 4) ^ 7), by positivity, ?_⟩
  intro p hp ξ hξ t ht ht1 y j hj
  let x := ((L^[j]) (fun y =>
    Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) •
      localPositiveCutoffCommutatorAmplitude d K k (p, ξ) y)) y
  by_cases hx : x = 0
  · change ‖_ • x‖ ≤ _
    rw [hx, smul_zero, norm_zero]
    positivity
  · have hm : ((p, ξ), y) ∈ tsupport (fun z : (d.centerDomain × positiveSpinors) × M =>
        ‖((L^[j]) (fun y =>
          Real.exp (-jointBranchPhase g hEnorm B ((z.1.1 : M), y) / (2 * t)) •
            localPositiveCutoffCommutatorAmplitude d K k z.1 y)) z.2‖) :=
      subset_tsupport _ (norm_ne_zero_iff.mpr hx)
    have hs := iterate_weighted_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
      (localPositiveCutoffCommutatorAmplitude d K k)
      (fun p y => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t))) j hm
    have he := localPositiveCutoffCommutatorAmplitude_iterate_phase_gap d hcov K k 0 ((p, ξ), y) hs
    exact rescaled_gaussian_lower_cutoff_norm_bound hc he.2 ht ht1 hCb x k j hj
      (hb p hp ξ hξ t ht ht1 y j hj)

#check @localPositiveCutoffCommutatorResidualWeight_bound
#print axioms localPositiveCutoffCommutatorResidualWeight_bound

/-- The actual amplitude with its residual time weight has uniform powers
4,2,0 after zero, one or two raw spatial iterates. This is a component estimate;
finite residual assembly and the original closed-square comparison are separate. -/
theorem localPositivePhaseResidualWeight_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k : ℕ) :
    let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : positiveSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ 2,
      ‖(t ^ k * (t⁻¹) ^ 3) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localPositivePhaseAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * t ^ (4 - 2 * j) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  let L := fun s x => rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)
  obtain ⟨Cb, hCb, hb⟩ := localPositivePhaseGaussian_bound d hcov hK hKc k 2
  have hc : 0 < d.radius ^ 2 / 2 := div_pos (pow_pos d.radius_pos 2) (by norm_num)
  refine ⟨Cb * ((Nat.factorial 7 : ℝ) / ((d.radius ^ 2 / 2) / 4) ^ 7), by positivity, ?_⟩
  intro p hp ξ hξ t ht ht1 y j hj
  let x := ((L^[j]) (fun y =>
    Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) •
      localPositivePhaseAmplitude d K k (p, ξ) y)) y
  by_cases hx : x = 0
  · change ‖_ • x‖ ≤ _
    rw [hx, smul_zero, norm_zero]
    positivity
  · have hm : ((p, ξ), y) ∈ tsupport (fun z : (d.centerDomain × positiveSpinors) × M =>
        ‖((L^[j]) (fun y =>
          Real.exp (-jointBranchPhase g hEnorm B ((z.1.1 : M), y) / (2 * t)) •
            localPositivePhaseAmplitude d K k z.1 y)) z.2‖) :=
      subset_tsupport _ (norm_ne_zero_iff.mpr hx)
    have hs := iterate_weighted_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
      (localPositivePhaseAmplitude d K k)
      (fun p y => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t))) j hm
    have he := localPositivePhaseAmplitude_iterate_phase_gap d hcov K k 0 ((p, ξ), y) hs
    exact rescaled_gaussian_cutoff_norm_bound hc he.2 ht ht1 hCb x k j hj
      (hb p hp ξ hξ t ht ht1 y j hj)

#check @localPositivePhaseResidualWeight_bound
#print axioms localPositivePhaseResidualWeight_bound

/-- The actual amplitude with its residual time weight has uniform powers
4,2,0 after zero, one or two raw spatial iterates. This is a component estimate;
finite residual assembly and the original closed-square comparison are separate. -/
theorem localNegativeTerminalResidualWeight_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc)  :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ 2,
      ‖t ^ 4 • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localNegativeTerminalAmplitude d K 6 (p, ξ) x)) y‖ ≤
        Cb * t ^ (4 - 2 * j) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
  obtain ⟨Cb, hCb, hb⟩ := localNegativeTerminalGaussian_bound d hcov hK hKc 6 2
  refine ⟨Cb, hCb, ?_⟩
  intro p hp ξ hξ t ht ht1 y j hj
  let x := ((L^[j]) (fun y =>
    Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) •
      localNegativeTerminalAmplitude d K 6 (p, ξ) y)) y
  by_cases hx : x = 0
  · change ‖_ • x‖ ≤ _
    rw [hx, smul_zero, norm_zero]
    positivity
  · have hm : ((p, ξ), y) ∈ tsupport (fun z : (d.centerDomain × negativeSpinors) × M =>
        ‖((L^[j]) (fun y =>
          Real.exp (-jointBranchPhase g hEnorm B ((z.1.1 : M), y) / (2 * t)) •
            localNegativeTerminalAmplitude d K 6 z.1 y)) z.2‖) :=
      subset_tsupport _ (norm_ne_zero_iff.mpr hx)
    have hs := iterate_weighted_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
      (localNegativeTerminalAmplitude d K 6)
      (fun p y => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t))) j hm
    have hcut := localNegativeTerminalAmplitude_iterate_tsupport_subset d hcov K 6 0 hs
    have he := localFamily_phase_nonneg d (d.cutoff_domain hcut)
    exact rescaled_gaussian_terminal_norm_bound he ht hCb x j hj
      (hb p hp ξ hξ t ht ht1 y j hj)

#check @localNegativeTerminalResidualWeight_bound
#print axioms localNegativeTerminalResidualWeight_bound

/-- The actual amplitude with its residual time weight has uniform powers
4,2,0 after zero, one or two raw spatial iterates. This is a component estimate;
finite residual assembly and the original closed-square comparison are separate. -/
theorem localNegativeCutoffCommutatorResidualWeight_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k : ℕ) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ 2,
      ‖(t ^ k * (t⁻¹) ^ 2) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localNegativeCutoffCommutatorAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * t ^ (4 - 2 * j) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
  obtain ⟨Cb, hCb, hb⟩ := localNegativeCutoffCommutatorGaussian_bound d hcov hK hKc k 2
  have hc : 0 < d.radius ^ 2 / 2 := div_pos (pow_pos d.radius_pos 2) (by norm_num)
  refine ⟨Cb * ((Nat.factorial 7 : ℝ) / ((d.radius ^ 2 / 2) / 4) ^ 7), by positivity, ?_⟩
  intro p hp ξ hξ t ht ht1 y j hj
  let x := ((L^[j]) (fun y =>
    Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) •
      localNegativeCutoffCommutatorAmplitude d K k (p, ξ) y)) y
  by_cases hx : x = 0
  · change ‖_ • x‖ ≤ _
    rw [hx, smul_zero, norm_zero]
    positivity
  · have hm : ((p, ξ), y) ∈ tsupport (fun z : (d.centerDomain × negativeSpinors) × M =>
        ‖((L^[j]) (fun y =>
          Real.exp (-jointBranchPhase g hEnorm B ((z.1.1 : M), y) / (2 * t)) •
            localNegativeCutoffCommutatorAmplitude d K k z.1 y)) z.2‖) :=
      subset_tsupport _ (norm_ne_zero_iff.mpr hx)
    have hs := iterate_weighted_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
      (localNegativeCutoffCommutatorAmplitude d K k)
      (fun p y => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t))) j hm
    have he := localNegativeCutoffCommutatorAmplitude_iterate_phase_gap d hcov K k 0 ((p, ξ), y) hs
    exact rescaled_gaussian_lower_cutoff_norm_bound hc he.2 ht ht1 hCb x k j hj
      (hb p hp ξ hξ t ht ht1 y j hj)

#check @localNegativeCutoffCommutatorResidualWeight_bound
#print axioms localNegativeCutoffCommutatorResidualWeight_bound

/-- The actual amplitude with its residual time weight has uniform powers
4,2,0 after zero, one or two raw spatial iterates. This is a component estimate;
finite residual assembly and the original closed-square comparison are separate. -/
theorem localNegativePhaseResidualWeight_bound
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Kc : Set d.centerDomain} (hKc : IsCompact Kc) (k : ℕ) :
    let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
    ∃ Cb ≥ 0, ∀ p ∈ Kc, ∀ ξ : negativeSpinors, ‖ξ‖ ≤ 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ y : M, ∀ j ≤ 2,
      ‖(t ^ k * (t⁻¹) ^ 3) • ((L^[j]) (fun x =>
        Real.exp (-jointBranchPhase g hEnorm B ((p : M), x) / (2 * t)) •
          localNegativePhaseAmplitude d K k (p, ξ) x)) y‖ ≤
        Cb * t ^ (4 - 2 * j) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  let L := fun s x => rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)
  obtain ⟨Cb, hCb, hb⟩ := localNegativePhaseGaussian_bound d hcov hK hKc k 2
  have hc : 0 < d.radius ^ 2 / 2 := div_pos (pow_pos d.radius_pos 2) (by norm_num)
  refine ⟨Cb * ((Nat.factorial 7 : ℝ) / ((d.radius ^ 2 / 2) / 4) ^ 7), by positivity, ?_⟩
  intro p hp ξ hξ t ht ht1 y j hj
  let x := ((L^[j]) (fun y =>
    Real.exp (-jointBranchPhase g hEnorm B ((p : M), y) / (2 * t)) •
      localNegativePhaseAmplitude d K k (p, ξ) y)) y
  by_cases hx : x = 0
  · change ‖_ • x‖ ≤ _
    rw [hx, smul_zero, norm_zero]
    positivity
  · have hm : ((p, ξ), y) ∈ tsupport (fun z : (d.centerDomain × negativeSpinors) × M =>
        ‖((L^[j]) (fun y =>
          Real.exp (-jointBranchPhase g hEnorm B ((z.1.1 : M), y) / (2 * t)) •
            localNegativePhaseAmplitude d K k z.1 y)) z.2‖) :=
      subset_tsupport _ (norm_ne_zero_iff.mpr hx)
    have hs := iterate_weighted_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
      (localNegativePhaseAmplitude d K k)
      (fun p y => Real.exp (-jointBranchPhase g hEnorm B ((p.1 : M), y) / (2 * t))) j hm
    have he := localNegativePhaseAmplitude_iterate_phase_gap d hcov K k 0 ((p, ξ), y) hs
    exact rescaled_gaussian_cutoff_norm_bound hc he.2 ht ht1 hCb x k j hj
      (hb p hp ξ hξ t ht ht1 y j hj)

#check @localNegativePhaseResidualWeight_bound
#print axioms localNegativePhaseResidualWeight_bound

end IndexTheory.SpinCIndex.ProResidualAmplitudeWeightConsumer
