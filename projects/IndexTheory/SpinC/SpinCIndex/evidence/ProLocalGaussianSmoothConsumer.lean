import SpinCIndex.evidence.ProLocalSourceParameterConsumer
import SpinCIndex.evidence.ProLocalCompactGeometryConsumer
import SpinCIndex.evidence.ProSupportedSectionConsumer
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! Positive-time regularity and original L2 realization for actual Gaussian coefficients. -/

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
namespace IndexTheory.SpinCIndex.ProLocalGaussianSmoothConsumer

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

/-- Positive times as an actual open parameter manifold. -/
abbrev positiveTimeDomain : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

#check @positiveTimeDomain
#print positiveTimeDomain
#print axioms positiveTimeDomain

/-- The actual Gaussian times cutoff coefficient is globally jointly smooth
at every positive time, including across the original chart boundary. -/
theorem localPositiveCutoffGaussian_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, Real.exp (-jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2) / (2 * (z.1.2 : ℝ))) •
          localPositiveCutoffCoefficient d K (fun _ => z.1.1.2) k z.1.1.1 z.2⟩ :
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
  have hG : ContMDiffOn (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        Real.exp (-jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2) / (2 * (z.1.2 : ℝ)))) U := by
    apply Real.contDiff_exp.contMDiff.comp_contMDiffOn
    exact he.neg.div₀ (contMDiffOn_const.mul ht.contMDiffOn)
      (fun z _ => mul_ne_zero (by norm_num) z.1.2.property.ne')
  have hσ : ContMDiff (((I.prod 𝓘(ℝ, positiveSpinors)).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (((d.centerDomain × positiveSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localPositiveCutoffCoefficient d K (fun _ => z.1.1.2) k z.1.1.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) :=
    (localPositiveCutoffCoefficient_source_smooth d hcov hK k).comp
      (contMDiff_fst.prodMap contMDiff_id)
  apply contMDiff_parameter_section_of_cutoff_control
    (fun z => d.cutoff (z.1.1.1, z.2)) _ hU
  · intro z hz
    exact contMDiffWithinAt_parameter_smul_section _ _ (hG z hz) (hσ.contMDiffOn z hz)
  · intro z hz
    exact d.cutoff_domain (tsupport_comp_subset_preimage d.cutoff
      (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk continuous_snd) hz)
  · intro z hz
    simp only [localPositiveCutoffCoefficient, hz, zero_smul, smul_zero]

/-- These SAME actual positive-time Gaussian sections have their original
smooth-L2 representatives and the original volume-integral norm. -/
theorem localPositiveCutoffGaussian_smoothL2 [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) :
    ∃ s : ((d.centerDomain × positiveSpinors) × positiveTimeDomain) → PositiveSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y =
        Real.exp (-jointBranchPhase g hEnorm B ((p.1.1 : M), y) / (2 * (p.2 : ℝ))) •
          localPositiveCutoffCoefficient d K (fun _ => p.1.2) k p.1.1 y) ∧
      ∀ p, ‖positiveSmoothEmbedding C g (s p)‖ ^ 2 =
        ∫ y, ‖Real.exp (-jointBranchPhase g hEnorm B ((p.1.1 : M), y) / (2 * (p.2 : ℝ))) •
          localPositiveCutoffCoefficient d K (fun _ => p.1.2) k p.1.1 y‖ ^ 2 ∂riemannianVolumeMeasure I M g := by
  exact originalPositiveJointSection_smoothL2 C g _
    (localPositiveCutoffGaussian_smooth d hcov hK k)

#check @localPositiveCutoffGaussian_smooth
#print axioms localPositiveCutoffGaussian_smooth
#check @localPositiveCutoffGaussian_smoothL2
#print axioms localPositiveCutoffGaussian_smoothL2

/-- The actual Gaussian times cutoff coefficient is globally jointly smooth
at every positive time, including across the original chart boundary. -/
theorem localNegativeCutoffGaussian_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) :
    ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, Real.exp (-jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2) / (2 * (z.1.2 : ℝ))) •
          localNegativeCutoffCoefficient d K (fun _ => z.1.1.2) k z.1.1.1 z.2⟩ :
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
  have hG : ContMDiffOn (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        Real.exp (-jointBranchPhase g hEnorm B ((z.1.1.1 : M), z.2) / (2 * (z.1.2 : ℝ)))) U := by
    apply Real.contDiff_exp.contMDiff.comp_contMDiffOn
    exact he.neg.div₀ (contMDiffOn_const.mul ht.contMDiffOn)
      (fun z _ => mul_ne_zero (by norm_num) z.1.2.property.ne')
  have hσ : ContMDiff (((I.prod 𝓘(ℝ, negativeSpinors)).prod 𝓘(ℝ, ℝ)).prod I)
      (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (((d.centerDomain × negativeSpinors) × positiveTimeDomain)) × M =>
        (⟨z.2, localNegativeCutoffCoefficient d K (fun _ => z.1.1.2) k z.1.1.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) :=
    (localNegativeCutoffCoefficient_source_smooth d hcov hK k).comp
      (contMDiff_fst.prodMap contMDiff_id)
  apply contMDiff_parameter_section_of_cutoff_control
    (fun z => d.cutoff (z.1.1.1, z.2)) _ hU
  · intro z hz
    exact contMDiffWithinAt_parameter_smul_section _ _ (hG z hz) (hσ.contMDiffOn z hz)
  · intro z hz
    exact d.cutoff_domain (tsupport_comp_subset_preimage d.cutoff
      (((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk continuous_snd) hz)
  · intro z hz
    simp only [localNegativeCutoffCoefficient, hz, zero_smul, smul_zero]

/-- These SAME actual positive-time Gaussian sections have their original
smooth-L2 representatives and the original volume-integral norm. -/
theorem localNegativeCutoffGaussian_smoothL2 [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) :
    ∃ s : ((d.centerDomain × negativeSpinors) × positiveTimeDomain) → NegativeSmoothL2 C g,
      (∀ p y, toSection I (riemannianVolumeMeasure I M g) (s p) y =
        Real.exp (-jointBranchPhase g hEnorm B ((p.1.1 : M), y) / (2 * (p.2 : ℝ))) •
          localNegativeCutoffCoefficient d K (fun _ => p.1.2) k p.1.1 y) ∧
      ∀ p, ‖negativeSmoothEmbedding C g (s p)‖ ^ 2 =
        ∫ y, ‖Real.exp (-jointBranchPhase g hEnorm B ((p.1.1 : M), y) / (2 * (p.2 : ℝ))) •
          localNegativeCutoffCoefficient d K (fun _ => p.1.2) k p.1.1 y‖ ^ 2 ∂riemannianVolumeMeasure I M g := by
  exact originalNegativeJointSection_smoothL2 C g _
    (localNegativeCutoffGaussian_smooth d hcov hK k)

#check @localNegativeCutoffGaussian_smooth
#print axioms localNegativeCutoffGaussian_smooth
#check @localNegativeCutoffGaussian_smoothL2
#print axioms localNegativeCutoffGaussian_smoothL2

end IndexTheory.SpinCIndex.ProLocalGaussianSmoothConsumer
