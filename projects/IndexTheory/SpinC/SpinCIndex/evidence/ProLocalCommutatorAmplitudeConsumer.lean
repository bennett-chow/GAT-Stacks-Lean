import SpinCIndex.evidence.ProLocalSourceSupportConsumer
import SpinCIndex.evidence.ProLocalTerminalAmplitudeConsumer
import SpinCIndex.evidence.ProCutoffCommutatorConsumer
import SpinCIndex.evidence.ProCutoffPhaseGapConsumer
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
open IndexTheory.SpinCIndex.ProParameterCoefficientConsumer
open IndexTheory.SpinCIndex.ProOpenRecursionConsumer
open IndexTheory.SpinCIndex.ProUncutSourceParameterConsumer
open IndexTheory.SpinCIndex.ProLocalNativeJointConsumer
open IndexTheory.SpinCIndex.ProBundleSupportConsumer
open IndexTheory.SpinCIndex.FamilyCutoffProbe
open IndexTheory.SpinCIndex.ProLocalTerminalAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProLocalSourceSupportConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
namespace IndexTheory.SpinCIndex.ProLocalCommutatorAmplitudeConsumer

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

/-- The actual coefficient of the cutoff residual with time power m-2.
Both gradient and Laplacian terms, their signs and the factor two are retained. -/
def localPositiveCutoffCommutatorAmplitude
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (k : ℕ) (p : d.centerDomain × positiveSpinors) (y : M) : C.positiveCore.Fiber y :=
  (-2 : ℝ) • A.positiveCovariantDerivative
    (localPositiveNativeCoefficient d K p.1 p.2 k) y
      (gradientFun g (fun x => d.cutoff (p.1, x)) y) -
    laplacian (LeviCivita g) g (fun x => d.cutoff (p.1, x)) y •
      localPositiveNativeCoefficient d K p.1 p.2 k y

/-- The differential-expression amplitude equals chi L(a_k)-L(chi a_k)
GLOBALLY for the same original operator. Outside the native chart the proof
uses zero germs; no smoothness of the arbitrary uncut extension is assumed. -/
theorem localPositiveCutoffCommutatorAmplitude_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) (p : d.centerDomain × positiveSpinors) (y : M) :
    localPositiveCutoffCommutatorAmplitude d K k p y =
      localPositiveTerminalAmplitude d K k p y -
        (rawBundleConnLap g A.positiveCovariantDerivative
          (localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1) y -
          K y (localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1 y)) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  by_cases hy : ((p.1 : M), y) ∈ d.outputDomain
  · have hχ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun x => d.cutoff (p.1, x)) y :=
      ((d.cutoff_smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).of_le (by simp)
    have hn : y ∈ (localFamilyChart d p.1).target := by rw [localFamilyChart_target]; exact hy
    have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
        (fun x => (⟨x, localPositiveNativeCoefficient d K p.1 p.2 k x⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) y :=
      ((localPositiveNativeCoefficient_smooth d hcov hK p.1 p.2 k).contMDiffAt
        ((localFamilyChart d p.1).open_target.mem_nhds hn)).of_le (by simp)
    have hcut : localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1 =
        fun x => d.cutoff (p.1, x) • localPositiveNativeCoefficient d K p.1 p.2 k x :=
      funext (fun x => (localPositiveNativeCoefficient_cutoff_eq d hcov hK p.1 p.2 k x).symm)
    rw [hcut]
    unfold localPositiveCutoffCommutatorAmplitude localPositiveTerminalAmplitude
    rw [rawBundleConnLap_smul g A.positiveCovariantDerivative hχ hσ]
    simp only [map_smul]
    module
  · have hout : (p.1, y) ∉ tsupport d.cutoff := fun hs => hy (d.cutoff_domain hs)
    have hzero := family_cutoff_slice_eventually_zero d.cutoff hout
    have hder := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hzero
    have hs : ∀ᶠ x in 𝓝 y, localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1 x = 0 := by
      filter_upwards [hzero] with x hx
      simp only [localPositiveCutoffCoefficient, hx, zero_smul]
    have hΔ := rawBundleConnLap_eq_zero_of_eventuallyEq_zero g A.positiveCovariantDerivative hs
    simp only [localPositiveCutoffCommutatorAmplitude, localPositiveTerminalAmplitude,
      hder.1, hder.2, map_zero, zero_smul, smul_zero, hzero.self_of_nhds,
      hs.self_of_nhds, hΔ, sub_self]

/-- The actual cutoff commutator amplitude is globally jointly smooth in
center, source spinor and output, including across the zero extension. -/
theorem localPositiveCutoffCommutatorAmplitude_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, localPositiveCutoffCommutatorAmplitude d K k z.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  have hL := contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, positiveSpinors)) (P := d.centerDomain × positiveSpinors)
    (σ := fun p : d.centerDomain × positiveSpinors =>
      localPositiveCutoffCoefficient d K (fun _ => p.2) k p.1)
    g A.positiveCovariantDerivative hcov K hK isOpen_univ
    (localPositiveCutoffCoefficient_source_smooth d hcov hK k).contMDiffOn 1
  simp only [Function.iterate_one] at hL
  have hh := (localPositiveTerminalAmplitude_smooth d hcov hK k).add_bundle
    ((contMDiff_const (c := (-1 : ℝ))).smul_bundle (contMDiffOn_univ.mp hL))
  apply hh.congr
  intro z
  simp only [neg_one_smul, ← sub_eq_add_neg]
  rw [localPositiveCutoffCommutatorAmplitude_eq d hcov hK]

/-- All finite raw spatial iterates of this SAME amplitude retain joint smoothness. -/
theorem localPositiveCutoffCommutatorAmplitude_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k j : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
          (localPositiveCutoffCommutatorAmplitude d K k z.1) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, positiveSpinors)) g A.positiveCovariantDerivative hcov K hK
    isOpen_univ (localPositiveCutoffCommutatorAmplitude_smooth d hcov hK k).contMDiffOn j


#check @localPositiveCutoffCommutatorAmplitude_smooth
#print axioms localPositiveCutoffCommutatorAmplitude_smooth
#check @localPositiveCutoffCommutatorAmplitude_iterate_smooth
#print axioms localPositiveCutoffCommutatorAmplitude_iterate_smooth

/-- Every raw iterate has joint closed support in the SAME derivative
annulus. The source spinor varies, and the potential needs no regularity
for this locality conclusion. -/
theorem localPositiveCutoffCommutatorAmplitude_iterate_tsupport_annulus
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (k j : ℕ) :
    tsupport (fun z : (d.centerDomain × positiveSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
        (localPositiveCutoffCommutatorAmplitude d K k z.1) z.2‖) ⊆
      {z | ∃ v ∈ Metric.closedBall (0 : Model4) (2 * d.radius),
        d.radius ≤ ‖v‖ ∧ z.2 = framedSlice g hEnorm q B z.1.1 v} := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  apply (iterate_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
    (localPositiveCutoffCommutatorAmplitude d K k) j).trans
  apply localFamily_source_amplitude_tsupport_annulus d
  intro z hz
  contrapose! hz
  simp only [localPositiveCutoffCommutatorAmplitude, hz.1, hz.2, map_zero,
    smul_zero, zero_smul, sub_zero, norm_zero]

/-- The actual branch phase has the same positive lower gap on the entire
closed support of each iterate, including its source-parameter closure. -/
theorem localPositiveCutoffCommutatorAmplitude_iterate_phase_gap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (k j : ℕ) :
    ∀ z ∈ tsupport (fun z : (d.centerDomain × positiveSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
        (localPositiveCutoffCommutatorAmplitude d K k z.1) z.2‖),
      ((z.1.1 : M), z.2) ∈ d.outputDomain ∧
        d.radius ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((z.1.1 : M), z.2) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  have hf : ∀ z : (d.centerDomain × positiveSpinors) × M,
      ‖localPositiveCutoffCommutatorAmplitude d K k z.1 z.2‖ ≠ 0 →
        laplacian (LeviCivita g) g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 ∨
          gradientFun g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 := by
    intro z hz
    contrapose! hz
    simp only [localPositiveCutoffCommutatorAmplitude, hz.1, hz.2, map_zero,
      smul_zero, zero_smul, sub_zero, norm_zero]
  intro z hz
  exact localFamily_source_amplitude_tsupport_phase_gap d
    (fun z : (d.centerDomain × positiveSpinors) × M =>
      ‖localPositiveCutoffCommutatorAmplitude d K k z.1 z.2‖) hf z
    (iterate_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
      (localPositiveCutoffCommutatorAmplitude d K k) j hz)

#check @localPositiveCutoffCommutatorAmplitude_iterate_tsupport_annulus
#print axioms localPositiveCutoffCommutatorAmplitude_iterate_tsupport_annulus
#check @localPositiveCutoffCommutatorAmplitude_iterate_phase_gap
#print axioms localPositiveCutoffCommutatorAmplitude_iterate_phase_gap

#check @localPositiveCutoffCommutatorAmplitude
#print axioms localPositiveCutoffCommutatorAmplitude
#check @localPositiveCutoffCommutatorAmplitude_eq
#print axioms localPositiveCutoffCommutatorAmplitude_eq


/-- The actual coefficient of the cutoff residual with time power m-2.
Both gradient and Laplacian terms, their signs and the factor two are retained. -/
def localNegativeCutoffCommutatorAmplitude
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (k : ℕ) (p : d.centerDomain × negativeSpinors) (y : M) : C.negativeCore.Fiber y :=
  (-2 : ℝ) • A.negativeCovariantDerivative
    (localNegativeNativeCoefficient d K p.1 p.2 k) y
      (gradientFun g (fun x => d.cutoff (p.1, x)) y) -
    laplacian (LeviCivita g) g (fun x => d.cutoff (p.1, x)) y •
      localNegativeNativeCoefficient d K p.1 p.2 k y

/-- The differential-expression amplitude equals chi L(a_k)-L(chi a_k)
GLOBALLY for the same original operator. Outside the native chart the proof
uses zero germs; no smoothness of the arbitrary uncut extension is assumed. -/
theorem localNegativeCutoffCommutatorAmplitude_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) (p : d.centerDomain × negativeSpinors) (y : M) :
    localNegativeCutoffCommutatorAmplitude d K k p y =
      localNegativeTerminalAmplitude d K k p y -
        (rawBundleConnLap g A.negativeCovariantDerivative
          (localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1) y -
          K y (localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1 y)) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  by_cases hy : ((p.1 : M), y) ∈ d.outputDomain
  · have hχ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun x => d.cutoff (p.1, x)) y :=
      ((d.cutoff_smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).of_le (by simp)
    have hn : y ∈ (localFamilyChart d p.1).target := by rw [localFamilyChart_target]; exact hy
    have hσ : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
        (fun x => (⟨x, localNegativeNativeCoefficient d K p.1 p.2 k x⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) y :=
      ((localNegativeNativeCoefficient_smooth d hcov hK p.1 p.2 k).contMDiffAt
        ((localFamilyChart d p.1).open_target.mem_nhds hn)).of_le (by simp)
    have hcut : localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1 =
        fun x => d.cutoff (p.1, x) • localNegativeNativeCoefficient d K p.1 p.2 k x :=
      funext (fun x => (localNegativeNativeCoefficient_cutoff_eq d hcov hK p.1 p.2 k x).symm)
    rw [hcut]
    unfold localNegativeCutoffCommutatorAmplitude localNegativeTerminalAmplitude
    rw [rawBundleConnLap_smul g A.negativeCovariantDerivative hχ hσ]
    simp only [map_smul]
    module
  · have hout : (p.1, y) ∉ tsupport d.cutoff := fun hs => hy (d.cutoff_domain hs)
    have hzero := family_cutoff_slice_eventually_zero d.cutoff hout
    have hder := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hzero
    have hs : ∀ᶠ x in 𝓝 y, localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1 x = 0 := by
      filter_upwards [hzero] with x hx
      simp only [localNegativeCutoffCoefficient, hx, zero_smul]
    have hΔ := rawBundleConnLap_eq_zero_of_eventuallyEq_zero g A.negativeCovariantDerivative hs
    simp only [localNegativeCutoffCommutatorAmplitude, localNegativeTerminalAmplitude,
      hder.1, hder.2, map_zero, zero_smul, smul_zero, hzero.self_of_nhds,
      hs.self_of_nhds, hΔ, sub_self]

/-- The actual cutoff commutator amplitude is globally jointly smooth in
center, source spinor and output, including across the zero extension. -/
theorem localNegativeCutoffCommutatorAmplitude_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, localNegativeCutoffCommutatorAmplitude d K k z.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  have hL := contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, negativeSpinors)) (P := d.centerDomain × negativeSpinors)
    (σ := fun p : d.centerDomain × negativeSpinors =>
      localNegativeCutoffCoefficient d K (fun _ => p.2) k p.1)
    g A.negativeCovariantDerivative hcov K hK isOpen_univ
    (localNegativeCutoffCoefficient_source_smooth d hcov hK k).contMDiffOn 1
  simp only [Function.iterate_one] at hL
  have hh := (localNegativeTerminalAmplitude_smooth d hcov hK k).add_bundle
    ((contMDiff_const (c := (-1 : ℝ))).smul_bundle (contMDiffOn_univ.mp hL))
  apply hh.congr
  intro z
  simp only [neg_one_smul, ← sub_eq_add_neg]
  rw [localNegativeCutoffCommutatorAmplitude_eq d hcov hK]

/-- All finite raw spatial iterates of this SAME amplitude retain joint smoothness. -/
theorem localNegativeCutoffCommutatorAmplitude_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k j : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
          (localNegativeCutoffCommutatorAmplitude d K k z.1) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, negativeSpinors)) g A.negativeCovariantDerivative hcov K hK
    isOpen_univ (localNegativeCutoffCommutatorAmplitude_smooth d hcov hK k).contMDiffOn j


#check @localNegativeCutoffCommutatorAmplitude_smooth
#print axioms localNegativeCutoffCommutatorAmplitude_smooth
#check @localNegativeCutoffCommutatorAmplitude_iterate_smooth
#print axioms localNegativeCutoffCommutatorAmplitude_iterate_smooth

/-- Every raw iterate has joint closed support in the SAME derivative
annulus. The source spinor varies, and the potential needs no regularity
for this locality conclusion. -/
theorem localNegativeCutoffCommutatorAmplitude_iterate_tsupport_annulus
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (k j : ℕ) :
    tsupport (fun z : (d.centerDomain × negativeSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
        (localNegativeCutoffCommutatorAmplitude d K k z.1) z.2‖) ⊆
      {z | ∃ v ∈ Metric.closedBall (0 : Model4) (2 * d.radius),
        d.radius ≤ ‖v‖ ∧ z.2 = framedSlice g hEnorm q B z.1.1 v} := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  apply (iterate_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
    (localNegativeCutoffCommutatorAmplitude d K k) j).trans
  apply localFamily_source_amplitude_tsupport_annulus d
  intro z hz
  contrapose! hz
  simp only [localNegativeCutoffCommutatorAmplitude, hz.1, hz.2, map_zero,
    smul_zero, zero_smul, sub_zero, norm_zero]

/-- The actual branch phase has the same positive lower gap on the entire
closed support of each iterate, including its source-parameter closure. -/
theorem localNegativeCutoffCommutatorAmplitude_iterate_phase_gap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (k j : ℕ) :
    ∀ z ∈ tsupport (fun z : (d.centerDomain × negativeSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
        (localNegativeCutoffCommutatorAmplitude d K k z.1) z.2‖),
      ((z.1.1 : M), z.2) ∈ d.outputDomain ∧
        d.radius ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((z.1.1 : M), z.2) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  have hf : ∀ z : (d.centerDomain × negativeSpinors) × M,
      ‖localNegativeCutoffCommutatorAmplitude d K k z.1 z.2‖ ≠ 0 →
        laplacian (LeviCivita g) g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 ∨
          gradientFun g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 := by
    intro z hz
    contrapose! hz
    simp only [localNegativeCutoffCommutatorAmplitude, hz.1, hz.2, map_zero,
      smul_zero, zero_smul, sub_zero, norm_zero]
  intro z hz
  exact localFamily_source_amplitude_tsupport_phase_gap d
    (fun z : (d.centerDomain × negativeSpinors) × M =>
      ‖localNegativeCutoffCommutatorAmplitude d K k z.1 z.2‖) hf z
    (iterate_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
      (localNegativeCutoffCommutatorAmplitude d K k) j hz)

#check @localNegativeCutoffCommutatorAmplitude_iterate_tsupport_annulus
#print axioms localNegativeCutoffCommutatorAmplitude_iterate_tsupport_annulus
#check @localNegativeCutoffCommutatorAmplitude_iterate_phase_gap
#print axioms localNegativeCutoffCommutatorAmplitude_iterate_phase_gap

#check @localNegativeCutoffCommutatorAmplitude
#print axioms localNegativeCutoffCommutatorAmplitude
#check @localNegativeCutoffCommutatorAmplitude_eq
#print axioms localNegativeCutoffCommutatorAmplitude_eq


end IndexTheory.SpinCIndex.ProLocalCommutatorAmplitudeConsumer
