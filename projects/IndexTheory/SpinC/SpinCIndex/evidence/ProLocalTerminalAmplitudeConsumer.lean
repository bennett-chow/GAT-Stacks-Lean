import SpinCIndex.evidence.ProLocalNativeJointConsumer
import SpinCIndex.evidence.ProSupportedSectionConsumer
import SpinCIndex.evidence.ProBundleSupportConsumer
import IndexTheory.Connection.ConnectionPotentialLaplacianParameter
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
namespace IndexTheory.SpinCIndex.ProLocalTerminalAmplitudeConsumer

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

/-- Every raw iterate of the SAME native coefficient is jointly smooth on
its actual center/source/output domain, retaining the arbitrary exterior extension. -/
theorem localPositiveNativeCoefficient_iterate_joint_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k j : ℕ) :
    ContMDiffOn ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
          (localPositiveNativeCoefficient d K z.1.1 z.1.2 k) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | ((z.1.1 : M), z.2) ∈ d.outputDomain} := by
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, positiveSpinors)) (P := d.centerDomain × positiveSpinors)
    (σ := fun p : d.centerDomain × positiveSpinors => localPositiveNativeCoefficient d K p.1 p.2 k)
    (U := {z : (d.centerDomain × positiveSpinors) × M | ((z.1.1 : M), z.2) ∈ d.outputDomain})
    g A.positiveCovariantDerivative hcov K hK
    (d.outputDomain.isOpen.preimage
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
    (localPositiveNativeCoefficient_joint_smooth d hcov hK k) j

/-- Terminal-source amplitude in the exact cutoff residual: chi L(a_k).
The SAME cutoff totalizes the native source without exterior regularity assumptions. -/
def localPositiveTerminalAmplitude
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (k : ℕ) (p : d.centerDomain × positiveSpinors) (y : M) : C.positiveCore.Fiber y :=
  d.cutoff (p.1, y) •
    (rawBundleConnLap g A.positiveCovariantDerivative
      (localPositiveNativeCoefficient d K p.1 p.2 k) y -
      K y (localPositiveNativeCoefficient d K p.1 p.2 k y))

/-- The actual terminal-source amplitude is globally jointly smooth in
center, source spinor and output, including across the zero extension. -/
theorem localPositiveTerminalAmplitude_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, localPositiveTerminalAmplitude d K k z.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  have hsource := localPositiveNativeCoefficient_iterate_joint_smooth d hcov hK k 1
  simp only [Function.iterate_one] at hsource
  refine contMDiff_parameter_cutoff_section
    (fun z : (d.centerDomain × positiveSpinors) × M => d.cutoff (z.1.1, z.2))
    (fun z => rawBundleConnLap g A.positiveCovariantDerivative
      (localPositiveNativeCoefficient d K z.1.1 z.1.2 k) z.2 -
        K z.2 (localPositiveNativeCoefficient d K z.1.1 z.1.2 k z.2))
    (d.outputDomain.isOpen.preimage
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
    (d.cutoff_smooth.comp (contMDiff_fst.prodMap contMDiff_id)).contMDiffOn hsource ?_
  intro z hz
  exact d.cutoff_domain (tsupport_comp_subset_preimage d.cutoff
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd) hz)

/-- All finite raw spatial iterates of this SAME amplitude retain joint smoothness. -/
theorem localPositiveTerminalAmplitude_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k j : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, ((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
          (localPositiveTerminalAmplitude d K k z.1) z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, positiveSpinors)) g A.positiveCovariantDerivative hcov K hK
    isOpen_univ (localPositiveTerminalAmplitude_smooth d hcov hK k).contMDiffOn j

/-- Every iterate stays in the SAME joint closed cutoff support.
This locality statement needs no smoothness hypothesis on the potential. -/
theorem localPositiveTerminalAmplitude_iterate_tsupport_subset
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y) (k j : ℕ) :
    tsupport (fun z : (d.centerDomain × positiveSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.positiveCovariantDerivative σ x - K x (σ x))^[j])
        (localPositiveTerminalAmplitude d K k z.1) z.2‖) ⊆
      {z | (z.1.1, z.2) ∈ tsupport d.cutoff} := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  apply (iterate_bundleOperator_norm_tsupport_subset g A.positiveCovariantDerivative K
    (localPositiveTerminalAmplitude d K k) j).trans
  apply closure_minimal ?_
    ((isClosed_tsupport d.cutoff).preimage
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  intro z hz
  by_contra hout
  have hχ : d.cutoff (z.1.1, z.2) = 0 := image_eq_zero_of_notMem_tsupport hout
  exact hz (by simp only [localPositiveTerminalAmplitude, hχ, zero_smul, norm_zero])

#check @localPositiveNativeCoefficient_iterate_joint_smooth
#print axioms localPositiveNativeCoefficient_iterate_joint_smooth
#check @localPositiveTerminalAmplitude
#print axioms localPositiveTerminalAmplitude
#check @localPositiveTerminalAmplitude_smooth
#print axioms localPositiveTerminalAmplitude_smooth
#check @localPositiveTerminalAmplitude_iterate_smooth
#print axioms localPositiveTerminalAmplitude_iterate_smooth
#check @localPositiveTerminalAmplitude_iterate_tsupport_subset
#print axioms localPositiveTerminalAmplitude_iterate_tsupport_subset

/-- Every raw iterate of the SAME native coefficient is jointly smooth on
its actual center/source/output domain, retaining the arbitrary exterior extension. -/
theorem localNegativeNativeCoefficient_iterate_joint_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k j : ℕ) :
    ContMDiffOn ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
          (localNegativeNativeCoefficient d K z.1.1 z.1.2 k) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | ((z.1.1 : M), z.2) ∈ d.outputDomain} := by
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, negativeSpinors)) (P := d.centerDomain × negativeSpinors)
    (σ := fun p : d.centerDomain × negativeSpinors => localNegativeNativeCoefficient d K p.1 p.2 k)
    (U := {z : (d.centerDomain × negativeSpinors) × M | ((z.1.1 : M), z.2) ∈ d.outputDomain})
    g A.negativeCovariantDerivative hcov K hK
    (d.outputDomain.isOpen.preimage
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
    (localNegativeNativeCoefficient_joint_smooth d hcov hK k) j

/-- Terminal-source amplitude in the exact cutoff residual: chi L(a_k).
The SAME cutoff totalizes the native source without exterior regularity assumptions. -/
def localNegativeTerminalAmplitude
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (k : ℕ) (p : d.centerDomain × negativeSpinors) (y : M) : C.negativeCore.Fiber y :=
  d.cutoff (p.1, y) •
    (rawBundleConnLap g A.negativeCovariantDerivative
      (localNegativeNativeCoefficient d K p.1 p.2 k) y -
      K y (localNegativeNativeCoefficient d K p.1 p.2 k y))

/-- The actual terminal-source amplitude is globally jointly smooth in
center, source spinor and output, including across the zero extension. -/
theorem localNegativeTerminalAmplitude_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, localNegativeTerminalAmplitude d K k z.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  have hsource := localNegativeNativeCoefficient_iterate_joint_smooth d hcov hK k 1
  simp only [Function.iterate_one] at hsource
  refine contMDiff_parameter_cutoff_section
    (fun z : (d.centerDomain × negativeSpinors) × M => d.cutoff (z.1.1, z.2))
    (fun z => rawBundleConnLap g A.negativeCovariantDerivative
      (localNegativeNativeCoefficient d K z.1.1 z.1.2 k) z.2 -
        K z.2 (localNegativeNativeCoefficient d K z.1.1 z.1.2 k z.2))
    (d.outputDomain.isOpen.preimage
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))
    (d.cutoff_smooth.comp (contMDiff_fst.prodMap contMDiff_id)).contMDiffOn hsource ?_
  intro z hz
  exact d.cutoff_domain (tsupport_comp_subset_preimage d.cutoff
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd) hz)

/-- All finite raw spatial iterates of this SAME amplitude retain joint smoothness. -/
theorem localNegativeTerminalAmplitude_iterate_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k j : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, ((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
          (localNegativeTerminalAmplitude d K k z.1) z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  apply contMDiffOn_univ.mp
  exact contMDiffOn_iterate_rawBundleConnLap_sub_partial
    (IP := I.prod 𝓘(ℝ, negativeSpinors)) g A.negativeCovariantDerivative hcov K hK
    isOpen_univ (localNegativeTerminalAmplitude_smooth d hcov hK k).contMDiffOn j

/-- Every iterate stays in the SAME joint closed cutoff support.
This locality statement needs no smoothness hypothesis on the potential. -/
theorem localNegativeTerminalAmplitude_iterate_tsupport_subset
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y) (k j : ℕ) :
    tsupport (fun z : (d.centerDomain × negativeSpinors) × M =>
      ‖((fun σ x => rawBundleConnLap g A.negativeCovariantDerivative σ x - K x (σ x))^[j])
        (localNegativeTerminalAmplitude d K k z.1) z.2‖) ⊆
      {z | (z.1.1, z.2) ∈ tsupport d.cutoff} := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  apply (iterate_bundleOperator_norm_tsupport_subset g A.negativeCovariantDerivative K
    (localNegativeTerminalAmplitude d K k) j).trans
  apply closure_minimal ?_
    ((isClosed_tsupport d.cutoff).preimage
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  intro z hz
  by_contra hout
  have hχ : d.cutoff (z.1.1, z.2) = 0 := image_eq_zero_of_notMem_tsupport hout
  exact hz (by simp only [localNegativeTerminalAmplitude, hχ, zero_smul, norm_zero])

#check @localNegativeNativeCoefficient_iterate_joint_smooth
#print axioms localNegativeNativeCoefficient_iterate_joint_smooth
#check @localNegativeTerminalAmplitude
#print axioms localNegativeTerminalAmplitude
#check @localNegativeTerminalAmplitude_smooth
#print axioms localNegativeTerminalAmplitude_smooth
#check @localNegativeTerminalAmplitude_iterate_smooth
#print axioms localNegativeTerminalAmplitude_iterate_smooth
#check @localNegativeTerminalAmplitude_iterate_tsupport_subset
#print axioms localNegativeTerminalAmplitude_iterate_tsupport_subset

end IndexTheory.SpinCIndex.ProLocalTerminalAmplitudeConsumer
