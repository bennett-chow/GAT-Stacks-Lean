import SpinCIndex.evidence.ProLocalGaussianSmoothConsumer
import SpinCIndex.evidence.ProLocalParametrixConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProJointL2ContinuityConsumer

/-! Joint regularity of the ACTUAL parametrix time derivative.

The phase is only smooth on the retained chart domain. Cutoff support proves
smoothness across its boundary; no smooth uncut extension is postulated. -/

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
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
namespace IndexTheory.SpinCIndex.ProLocalParametrixDerivativeConsumer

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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- The explicit genuine time-derivative section is jointly smooth in center,
original source, positive time and output, including across the chart boundary. -/
theorem localPositiveParametrixTimeDerivative_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (N : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localPositiveParametrixTimeDerivative d K N z.1.1 z.1.2 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  let U : Set ((((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M) :=
    {z | ((z.1.1.1 : M), z.2) ∈ d.outputDomain}
  have hπ : ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod I) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M => ((z.1.1.1 : M), z.2)) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_fst)).prodMap contMDiff_id
  have hU : IsOpen U := d.outputDomain.isOpen.preimage hπ.continuous
  have he : ContMDiffOn (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2)) U :=
    (localFamily_phase_smooth d).comp hπ.contMDiffOn (fun _ hz => hz)
  have ht : ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M => (z.1.2 : ℝ)) :=
    contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_fst)
  have hp := ((contMDiff_const.mul ht).pow 2).inv₀ (fun z =>
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero)
      z.1.2.property.ne'))
  have hG : ContMDiffOn (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        Real.exp (-jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2) / (2 * (z.1.2 : ℝ)))) U := by
    apply Real.contDiff_exp.contMDiff.comp_contMDiffOn
    exact he.neg.div₀ (contMDiffOn_const.mul ht.contMDiffOn)
      (fun z _ => mul_ne_zero (by norm_num) z.1.2.property.ne')
  have hlog : ContMDiffOn (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2) / (2 * (z.1.2 : ℝ) ^ 2) -
          4 / (2 * (z.1.2 : ℝ))) U :=
    (he.div₀ (contMDiffOn_const.mul (ht.pow 2).contMDiffOn)
      (fun z _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 z.1.2.property.ne'))).sub
      (contMDiffOn_const.div₀ (contMDiffOn_const.mul ht.contMDiffOn)
        (fun z _ => mul_ne_zero (by norm_num) z.1.2.property.ne'))
  have ha (k : ℕ) : ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localPositiveCutoffCoefficient d K (fun _ => z.1.1.2) k z.1.1.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) :=
    (localPositiveCutoffCoefficient_source_smooth d hcov hK k).comp
      (contMDiff_fst.prodMap contMDiff_id)
  have hsum := contMDiff_snd.sum_bundle (Finset.range (N + 1))
    (fun k _ => (ht.pow k).smul_bundle (ha k))
  have hdsum := contMDiff_snd.sum_bundle (Finset.range (N + 1))
    (fun k _ => ((contMDiff_const (c := (k : ℝ))).mul (ht.pow (k - 1))).smul_bundle (ha k))
  apply contMDiff_parameter_section_of_cutoff_control
    (fun z => d.cutoff (z.1.1.1, z.2)) _ hU
  · intro z hz
    exact ((hp.contMDiffOn.mul hG).smul_bundle
      ((hlog.smul_bundle hsum.contMDiffOn).add_bundle hdsum.contMDiffOn)) z hz
  · intro z hz
    exact d.cutoff_domain (tsupport_comp_subset_preimage d.cutoff
      (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk continuous_snd) hz)
  · intro z hz
    simp [localPositiveParametrixTimeDerivative, localPositiveCutoffCoefficient, hz]

/-- The SAME actual derivative sections have original smooth-L2 values and
joint continuity in that original Hilbert completion. -/
theorem localPositiveParametrixTimeDerivative_L2_continuous [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (N : ℕ) :
    ∃ s : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y =
        localPositiveParametrixTimeDerivative d K N p.1 p.2 y) ∧
      Continuous (fun p => positiveSmoothEmbedding C g (s p)) := by
  obtain ⟨s, hs, _⟩ := originalPositiveJointSection_smoothL2
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × positiveSpinors) × positiveTimeDomain) C g
    (fun p y => localPositiveParametrixTimeDerivative d K N p.1 p.2 y)
    (localPositiveParametrixTimeDerivative_smooth d hcov hK N)
  refine ⟨s, hs, ?_⟩
  apply originalPositiveSmoothL2_continuous_of_joint_smooth
    (IP := (I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ))
  simpa only [hs] using localPositiveParametrixTimeDerivative_smooth d hcov hK N

#check @localPositiveParametrixTimeDerivative_smooth
#print axioms localPositiveParametrixTimeDerivative_smooth
#check @localPositiveParametrixTimeDerivative_L2_continuous
#print axioms localPositiveParametrixTimeDerivative_L2_continuous

/-- The explicit genuine time-derivative section is jointly smooth in center,
original source, positive time and output, including across the chart boundary. -/
theorem localNegativeParametrixTimeDerivative_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (N : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localNegativeParametrixTimeDerivative d K N z.1.1 z.1.2 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  let U : Set ((((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M) :=
    {z | ((z.1.1.1 : M), z.2) ∈ d.outputDomain}
  have hπ : ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) (I.prod I) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M => ((z.1.1.1 : M), z.2)) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_fst)).prodMap contMDiff_id
  have hU : IsOpen U := d.outputDomain.isOpen.preimage hπ.continuous
  have he : ContMDiffOn (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2)) U :=
    (localFamily_phase_smooth d).comp hπ.contMDiffOn (fun _ hz => hz)
  have ht : ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M => (z.1.2 : ℝ)) :=
    contMDiff_subtype_val.comp (contMDiff_snd.comp contMDiff_fst)
  have hp := ((contMDiff_const.mul ht).pow 2).inv₀ (fun z =>
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero)
      z.1.2.property.ne'))
  have hG : ContMDiffOn (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        Real.exp (-jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2) / (2 * (z.1.2 : ℝ)))) U := by
    apply Real.contDiff_exp.contMDiff.comp_contMDiffOn
    exact he.neg.div₀ (contMDiffOn_const.mul ht.contMDiffOn)
      (fun z _ => mul_ne_zero (by norm_num) z.1.2.property.ne')
  have hlog : ContMDiffOn (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2) / (2 * (z.1.2 : ℝ) ^ 2) -
          4 / (2 * (z.1.2 : ℝ))) U :=
    (he.div₀ (contMDiffOn_const.mul (ht.pow 2).contMDiffOn)
      (fun z _ => mul_ne_zero (by norm_num) (pow_ne_zero 2 z.1.2.property.ne'))).sub
      (contMDiffOn_const.div₀ (contMDiffOn_const.mul ht.contMDiffOn)
        (fun z _ => mul_ne_zero (by norm_num) z.1.2.property.ne'))
  have ha (k : ℕ) : ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localNegativeCutoffCoefficient d K (fun _ => z.1.1.2) k z.1.1.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) :=
    (localNegativeCutoffCoefficient_source_smooth d hcov hK k).comp
      (contMDiff_fst.prodMap contMDiff_id)
  have hsum := contMDiff_snd.sum_bundle (Finset.range (N + 1))
    (fun k _ => (ht.pow k).smul_bundle (ha k))
  have hdsum := contMDiff_snd.sum_bundle (Finset.range (N + 1))
    (fun k _ => ((contMDiff_const (c := (k : ℝ))).mul (ht.pow (k - 1))).smul_bundle (ha k))
  apply contMDiff_parameter_section_of_cutoff_control
    (fun z => d.cutoff (z.1.1.1, z.2)) _ hU
  · intro z hz
    exact ((hp.contMDiffOn.mul hG).smul_bundle
      ((hlog.smul_bundle hsum.contMDiffOn).add_bundle hdsum.contMDiffOn)) z hz
  · intro z hz
    exact d.cutoff_domain (tsupport_comp_subset_preimage d.cutoff
      (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk continuous_snd) hz)
  · intro z hz
    simp [localNegativeParametrixTimeDerivative, localNegativeCutoffCoefficient, hz]

/-- The SAME actual derivative sections have original smooth-L2 values and
joint continuity in that original Hilbert completion. -/
theorem localNegativeParametrixTimeDerivative_L2_continuous [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (N : ℕ) :
    ∃ s : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y =
        localNegativeParametrixTimeDerivative d K N p.1 p.2 y) ∧
      Continuous (fun p => negativeSmoothEmbedding C g (s p)) := by
  obtain ⟨s, hs, _⟩ := originalNegativeJointSection_smoothL2
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ))
    (P := (d.centerDomain × negativeSpinors) × positiveTimeDomain) C g
    (fun p y => localNegativeParametrixTimeDerivative d K N p.1 p.2 y)
    (localNegativeParametrixTimeDerivative_smooth d hcov hK N)
  refine ⟨s, hs, ?_⟩
  apply originalNegativeSmoothL2_continuous_of_joint_smooth
    (IP := (I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ))
  simpa only [hs] using localNegativeParametrixTimeDerivative_smooth d hcov hK N

#check @localNegativeParametrixTimeDerivative_smooth
#print axioms localNegativeParametrixTimeDerivative_smooth
#check @localNegativeParametrixTimeDerivative_L2_continuous
#print axioms localNegativeParametrixTimeDerivative_L2_continuous

end IndexTheory.SpinCIndex.ProLocalParametrixDerivativeConsumer
