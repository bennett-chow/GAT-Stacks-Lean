import SpinCIndex.evidence.ProLocalCompactGeometryConsumer
import DifferentialGeometry.Geometry.Operator.GradientPairingRegularity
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
open IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer
namespace IndexTheory.SpinCIndex.ProLocalPhaseAmplitudeConsumer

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

/-- The positive phase-gradient amplitude in the cutoff residual with
inverse-time power m-3. The metric pairing equals de(grad chi); its sign is positive. -/
def localPositivePhaseAmplitude
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (k : ℕ) (p : d.centerDomain × positiveSpinors) (y : M) : C.positiveCore.Fiber y :=
  g.inner y (gradientFun g (fun x => jointBranchPhase g hEnorm B ((p.1 : M), x)) y)
    (gradientFun g (fun x => d.cutoff (p.1, x)) y) •
      localPositiveNativeCoefficient d K p.1 p.2 k y

/-- The exact differential pairing, on the same totalized phase and cutoff. -/
theorem localPositivePhaseAmplitude_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (k : ℕ) (p : d.centerDomain × positiveSpinors) (y : M) :
    localPositivePhaseAmplitude d K k p y =
      mvfderiv I (fun x => jointBranchPhase g hEnorm B ((p.1 : M), x)) y
        (gradientFun g (fun x => d.cutoff (p.1, x)) y) •
          localPositiveNativeCoefficient d K p.1 p.2 k y := by
  simp only [localPositivePhaseAmplitude, inner_gradientFun]

/-- Joint smoothness of the actual phase-gradient amplitude, including zero germs at the exterior. -/
theorem localPositivePhaseAmplitude_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, localPositivePhaseAmplitude d K k z.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  let U : Set ((d.centerDomain × positiveSpinors) × M) :=
    {z | ((z.1.1 : M), z.2) ∈ d.outputDomain}
  let F : Set ((d.centerDomain × positiveSpinors) × M) :=
    {z | (z.1.1, z.2) ∈ tsupport d.cutoff}
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod I) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M => ((z.1.1 : M), z.2)) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_fst)).prodMk contMDiff_snd
  have hU : IsOpen U := d.outputDomain.isOpen.preimage hπ.continuous
  have hF : IsClosed F := (isClosed_tsupport d.cutoff).preimage
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have he : ContMDiffOn ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        jointBranchPhase g hEnorm B ((z.1.1 : M), z.2)) U :=
    (localFamily_phase_smooth d).comp hπ.contMDiffOn (fun _ hz => hz)
  have hχ : ContMDiffOn ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M => d.cutoff (z.1.1, z.2)) U :=
    (d.cutoff_smooth.comp (contMDiff_fst.prodMap contMDiff_id)).contMDiffOn
  have hpair := contMDiffOn_inner_gradient_prod_of_isOpen
    (IP := I.prod 𝓘(ℝ, positiveSpinors))
    (f := fun p : d.centerDomain × positiveSpinors =>
      fun x => jointBranchPhase g hEnorm B ((p.1 : M), x))
    (h := fun p x => d.cutoff (p.1, x)) g hU he hχ
  have hlocal := hpair.smul_bundle (localPositiveNativeCoefficient_joint_smooth d hcov hK k)
  apply contMDiff_of_contMDiffOn_union_of_isOpen hlocal ?_ ?_ hU hF.isOpen_compl
  · have hz : ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I)
        (I.prod 𝓘(ℝ, positiveSpinors)) ∞
        (fun z : (d.centerDomain × positiveSpinors) × M =>
          (⟨z.2, (0 : C.positiveCore.Fiber z.2)⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) :=
      (contMDiff_zeroSection ℝ C.positiveCore.Fiber).comp contMDiff_snd
    apply hz.contMDiffOn.congr
    intro z hzf
    have hd := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (family_cutoff_slice_eventually_zero d.cutoff hzf)
    simp only [hd.2, map_zero, zero_smul]
  · exact Set.compl_subset_iff_union.mp
      (Set.compl_subset_compl.mpr (fun _ hz => d.cutoff_domain hz))

/-- All finite raw spatial iterates of this SAME amplitude retain joint smoothness. -/
theorem localPositivePhaseAmplitude_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k j : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
          (localPositivePhaseAmplitude d K k z.1) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, positiveSpinors)) g A.positiveCovariantDerivative hcov K hK
    isOpen_univ (localPositivePhaseAmplitude_smooth d hcov hK k).contMDiffOn j


/-- Every raw iterate has joint closed support in the SAME derivative
annulus. The source spinor varies, and the potential needs no regularity
for this locality conclusion. -/
theorem localPositivePhaseAmplitude_iterate_tsupport_annulus
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (k j : ℕ) :
    tsupport (fun z : (d.centerDomain × positiveSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
        (localPositivePhaseAmplitude d K k z.1) z.2‖) ⊆
      {z | ∃ v ∈ Metric.closedBall (0 : Model4) (2 * d.radius),
        d.radius ≤ ‖v‖ ∧ z.2 = framedSlice g hEnorm q B z.1.1 v} := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  apply (iterate_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
    (localPositivePhaseAmplitude d K k) j).trans
  apply localFamily_source_amplitude_tsupport_annulus d
  intro z hz
  contrapose! hz
  simp only [localPositivePhaseAmplitude, hz.2, map_zero,
    zero_smul, norm_zero]

/-- The actual branch phase has the same positive lower gap on the entire
closed support of each iterate, including its source-parameter closure. -/
theorem localPositivePhaseAmplitude_iterate_phase_gap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (k j : ℕ) :
    ∀ z ∈ tsupport (fun z : (d.centerDomain × positiveSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
        (localPositivePhaseAmplitude d K k z.1) z.2‖),
      ((z.1.1 : M), z.2) ∈ d.outputDomain ∧
        d.radius ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((z.1.1 : M), z.2) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  have hf : ∀ z : (d.centerDomain × positiveSpinors) × M,
      ‖localPositivePhaseAmplitude d K k z.1 z.2‖ ≠ 0 →
        laplacian (LeviCivita g) g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 ∨
          gradientFun g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 := by
    intro z hz
    contrapose! hz
    simp only [localPositivePhaseAmplitude, hz.2, map_zero,
      zero_smul, norm_zero]
  intro z hz
  exact localFamily_source_amplitude_tsupport_phase_gap d
    (fun z : (d.centerDomain × positiveSpinors) × M =>
      ‖localPositivePhaseAmplitude d K k z.1 z.2‖) hf z
    (iterate_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
      (localPositivePhaseAmplitude d K k) j hz)


#check @localPositivePhaseAmplitude
#print axioms localPositivePhaseAmplitude
#check @localPositivePhaseAmplitude_eq
#print axioms localPositivePhaseAmplitude_eq
#check @localPositivePhaseAmplitude_smooth
#print axioms localPositivePhaseAmplitude_smooth
#check @localPositivePhaseAmplitude_iterate_smooth
#print axioms localPositivePhaseAmplitude_iterate_smooth
#check @localPositivePhaseAmplitude_iterate_tsupport_annulus
#print axioms localPositivePhaseAmplitude_iterate_tsupport_annulus
#check @localPositivePhaseAmplitude_iterate_phase_gap
#print axioms localPositivePhaseAmplitude_iterate_phase_gap

/-- The positive phase-gradient amplitude in the cutoff residual with
inverse-time power m-3. The metric pairing equals de(grad chi); its sign is positive. -/
def localNegativePhaseAmplitude
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (k : ℕ) (p : d.centerDomain × negativeSpinors) (y : M) : C.negativeCore.Fiber y :=
  g.inner y (gradientFun g (fun x => jointBranchPhase g hEnorm B ((p.1 : M), x)) y)
    (gradientFun g (fun x => d.cutoff (p.1, x)) y) •
      localNegativeNativeCoefficient d K p.1 p.2 k y

/-- The exact differential pairing, on the same totalized phase and cutoff. -/
theorem localNegativePhaseAmplitude_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (k : ℕ) (p : d.centerDomain × negativeSpinors) (y : M) :
    localNegativePhaseAmplitude d K k p y =
      mvfderiv I (fun x => jointBranchPhase g hEnorm B ((p.1 : M), x)) y
        (gradientFun g (fun x => d.cutoff (p.1, x)) y) •
          localNegativeNativeCoefficient d K p.1 p.2 k y := by
  simp only [localNegativePhaseAmplitude, inner_gradientFun]

/-- Joint smoothness of the actual phase-gradient amplitude, including zero germs at the exterior. -/
theorem localNegativePhaseAmplitude_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, localNegativePhaseAmplitude d K k z.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  let U : Set ((d.centerDomain × negativeSpinors) × M) :=
    {z | ((z.1.1 : M), z.2) ∈ d.outputDomain}
  let F : Set ((d.centerDomain × negativeSpinors) × M) :=
    {z | (z.1.1, z.2) ∈ tsupport d.cutoff}
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod I) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M => ((z.1.1 : M), z.2)) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_fst)).prodMk contMDiff_snd
  have hU : IsOpen U := d.outputDomain.isOpen.preimage hπ.continuous
  have hF : IsClosed F := (isClosed_tsupport d.cutoff).preimage
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have he : ContMDiffOn ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        jointBranchPhase g hEnorm B ((z.1.1 : M), z.2)) U :=
    (localFamily_phase_smooth d).comp hπ.contMDiffOn (fun _ hz => hz)
  have hχ : ContMDiffOn ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M => d.cutoff (z.1.1, z.2)) U :=
    (d.cutoff_smooth.comp (contMDiff_fst.prodMap contMDiff_id)).contMDiffOn
  have hpair := contMDiffOn_inner_gradient_prod_of_isOpen
    (IP := I.prod 𝓘(ℝ, negativeSpinors))
    (f := fun p : d.centerDomain × negativeSpinors =>
      fun x => jointBranchPhase g hEnorm B ((p.1 : M), x))
    (h := fun p x => d.cutoff (p.1, x)) g hU he hχ
  have hlocal := hpair.smul_bundle (localNegativeNativeCoefficient_joint_smooth d hcov hK k)
  apply contMDiff_of_contMDiffOn_union_of_isOpen hlocal ?_ ?_ hU hF.isOpen_compl
  · have hz : ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I)
        (I.prod 𝓘(ℝ, negativeSpinors)) ∞
        (fun z : (d.centerDomain × negativeSpinors) × M =>
          (⟨z.2, (0 : C.negativeCore.Fiber z.2)⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) :=
      (contMDiff_zeroSection ℝ C.negativeCore.Fiber).comp contMDiff_snd
    apply hz.contMDiffOn.congr
    intro z hzf
    have hd := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g
      (family_cutoff_slice_eventually_zero d.cutoff hzf)
    simp only [hd.2, map_zero, zero_smul]
  · exact Set.compl_subset_iff_union.mp
      (Set.compl_subset_compl.mpr (fun _ hz => d.cutoff_domain hz))

/-- All finite raw spatial iterates of this SAME amplitude retain joint smoothness. -/
theorem localNegativePhaseAmplitude_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k j : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
          (localNegativePhaseAmplitude d K k z.1) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, negativeSpinors)) g A.negativeCovariantDerivative hcov K hK
    isOpen_univ (localNegativePhaseAmplitude_smooth d hcov hK k).contMDiffOn j


/-- Every raw iterate has joint closed support in the SAME derivative
annulus. The source spinor varies, and the potential needs no regularity
for this locality conclusion. -/
theorem localNegativePhaseAmplitude_iterate_tsupport_annulus
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (k j : ℕ) :
    tsupport (fun z : (d.centerDomain × negativeSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
        (localNegativePhaseAmplitude d K k z.1) z.2‖) ⊆
      {z | ∃ v ∈ Metric.closedBall (0 : Model4) (2 * d.radius),
        d.radius ≤ ‖v‖ ∧ z.2 = framedSlice g hEnorm q B z.1.1 v} := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  apply (iterate_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
    (localNegativePhaseAmplitude d K k) j).trans
  apply localFamily_source_amplitude_tsupport_annulus d
  intro z hz
  contrapose! hz
  simp only [localNegativePhaseAmplitude, hz.2, map_zero,
    zero_smul, norm_zero]

/-- The actual branch phase has the same positive lower gap on the entire
closed support of each iterate, including its source-parameter closure. -/
theorem localNegativePhaseAmplitude_iterate_phase_gap
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (k j : ℕ) :
    ∀ z ∈ tsupport (fun z : (d.centerDomain × negativeSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
        (localNegativePhaseAmplitude d K k z.1) z.2‖),
      ((z.1.1 : M), z.2) ∈ d.outputDomain ∧
        d.radius ^ 2 / 2 ≤ jointBranchPhase g hEnorm B ((z.1.1 : M), z.2) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  have hf : ∀ z : (d.centerDomain × negativeSpinors) × M,
      ‖localNegativePhaseAmplitude d K k z.1 z.2‖ ≠ 0 →
        laplacian (LeviCivita g) g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 ∨
          gradientFun g (fun x => d.cutoff (z.1.1, x)) z.2 ≠ 0 := by
    intro z hz
    contrapose! hz
    simp only [localNegativePhaseAmplitude, hz.2, map_zero,
      zero_smul, norm_zero]
  intro z hz
  exact localFamily_source_amplitude_tsupport_phase_gap d
    (fun z : (d.centerDomain × negativeSpinors) × M =>
      ‖localNegativePhaseAmplitude d K k z.1 z.2‖) hf z
    (iterate_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
      (localNegativePhaseAmplitude d K k) j hz)


#check @localNegativePhaseAmplitude
#print axioms localNegativePhaseAmplitude
#check @localNegativePhaseAmplitude_eq
#print axioms localNegativePhaseAmplitude_eq
#check @localNegativePhaseAmplitude_smooth
#print axioms localNegativePhaseAmplitude_smooth
#check @localNegativePhaseAmplitude_iterate_smooth
#print axioms localNegativePhaseAmplitude_iterate_smooth
#check @localNegativePhaseAmplitude_iterate_tsupport_annulus
#print axioms localNegativePhaseAmplitude_iterate_tsupport_annulus
#check @localNegativePhaseAmplitude_iterate_phase_gap
#print axioms localNegativePhaseAmplitude_iterate_phase_gap


end IndexTheory.SpinCIndex.ProLocalPhaseAmplitudeConsumer
