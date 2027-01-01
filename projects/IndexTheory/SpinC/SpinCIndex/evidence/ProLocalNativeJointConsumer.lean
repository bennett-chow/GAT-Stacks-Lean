import SpinCIndex.evidence.ProUncutSourceParameterConsumer
import SpinCIndex.evidence.ProLocalNativeCoefficientConsumer
import SpinCIndex.evidence.ProLocalSourceParameterConsumer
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
namespace IndexTheory.SpinCIndex.ProLocalNativeJointConsumer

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

private theorem localPositiveFamilyCoefficient_joint_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) :
    ContMDiffOn ((I.prod 𝓘(ℝ, positiveSpinors)).prod I)
      (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
          (framedSlice g hEnorm q B z.1.1)
          (fun y => (framedBranchInverse g hEnorm q B ((z.1.1 : M), y)).2)
          (fun v => framedDensity g hEnorm q B ((z.1.1 : M), v))
          (fun y => (localPositiveFrame d z.1.1 y).symm.toContinuousLinearEquiv.restrictScalars ℝ)
          z.1.2 k z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | ((z.1.1 : M), z.2) ∈ d.outputDomain} := by
  obtain ⟨hW, hΦS, hψS, hJS, hJposS, hΦW, hψU⟩ :=
    openCenter_recursion_geometry d.centerDomain
      ⟨Metric.ball (0 : Model4) (4 * d.radius), Metric.isOpen_ball⟩ d.outputDomain
      (fun p => framedSlice g hEnorm q B p)
      (fun p y => (framedBranchInverse g hEnorm q B (p, y)).2)
      (fun p v => framedDensity g hEnorm q B (p, v))
      d.forward_smooth d.density_smooth d.density_positive d.inverse d.inverse_smooth
      (fun z => (congrArg Prod.snd (d.inverse_eq z)).symm)
      (fun p v => (d.inverse_left (p, v)).choose)
  refine originalPositiveParameterCoefficient_source_smooth (IP := I)
    (Φ := fun p : d.centerDomain => framedSlice g hEnorm q B p)
    (Ψ := fun p y => (framedBranchInverse g hEnorm q B ((p : M), y)).2)
    (J := fun p v => framedDensity g hEnorm q B ((p : M), v))
    A g hcov hK (fun p y => (localPositiveFrame d p y).toContinuousLinearEquiv)
    Metric.isOpen_ball d.source_star hW hΦS hψS hJS hJposS hΦW hψU ?_ ?_
    k
  · exact (localPositiveFrame_forward_smooth d).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)
  · exact (localPositiveFrame_inverse_smooth d).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)


theorem localPositiveNativeCoefficient_joint_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) :
    ContMDiffOn ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, localPositiveNativeCoefficient d K z.1.1 z.1.2 k z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | ((z.1.1 : M), z.2) ∈ d.outputDomain} := by
  apply (localPositiveFamilyCoefficient_joint_smooth d hcov hK k).congr
  intro z hz
  congr 1
  exact localPositiveNativeCoefficient_eq d hcov hK z.1.1 z.1.2 k
    (by rw [localFamilyChart_target]; exact hz)

#check @localPositiveNativeCoefficient_joint_smooth
#print axioms localPositiveNativeCoefficient_joint_smooth



private theorem localNegativeFamilyCoefficient_joint_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) :
    ContMDiffOn ((I.prod 𝓘(ℝ, negativeSpinors)).prod I)
      (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
          (framedSlice g hEnorm q B z.1.1)
          (fun y => (framedBranchInverse g hEnorm q B ((z.1.1 : M), y)).2)
          (fun v => framedDensity g hEnorm q B ((z.1.1 : M), v))
          (fun y => (localNegativeFrame d z.1.1 y).symm.toContinuousLinearEquiv.restrictScalars ℝ)
          z.1.2 k z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | ((z.1.1 : M), z.2) ∈ d.outputDomain} := by
  obtain ⟨hW, hΦS, hψS, hJS, hJposS, hΦW, hψU⟩ :=
    openCenter_recursion_geometry d.centerDomain
      ⟨Metric.ball (0 : Model4) (4 * d.radius), Metric.isOpen_ball⟩ d.outputDomain
      (fun p => framedSlice g hEnorm q B p)
      (fun p y => (framedBranchInverse g hEnorm q B (p, y)).2)
      (fun p v => framedDensity g hEnorm q B (p, v))
      d.forward_smooth d.density_smooth d.density_positive d.inverse d.inverse_smooth
      (fun z => (congrArg Prod.snd (d.inverse_eq z)).symm)
      (fun p v => (d.inverse_left (p, v)).choose)
  refine originalNegativeParameterCoefficient_source_smooth (IP := I)
    (Φ := fun p : d.centerDomain => framedSlice g hEnorm q B p)
    (Ψ := fun p y => (framedBranchInverse g hEnorm q B ((p : M), y)).2)
    (J := fun p v => framedDensity g hEnorm q B ((p : M), v))
    A g hcov hK (fun p y => (localNegativeFrame d p y).toContinuousLinearEquiv)
    Metric.isOpen_ball d.source_star hW hΦS hψS hJS hJposS hΦW hψU ?_ ?_
    k
  · exact (localNegativeFrame_forward_smooth d).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)
  · exact (localNegativeFrame_inverse_smooth d).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)


theorem localNegativeNativeCoefficient_joint_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) :
    ContMDiffOn ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, localNegativeNativeCoefficient d K z.1.1 z.1.2 k z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | ((z.1.1 : M), z.2) ∈ d.outputDomain} := by
  apply (localNegativeFamilyCoefficient_joint_smooth d hcov hK k).congr
  intro z hz
  congr 1
  exact localNegativeNativeCoefficient_eq d hcov hK z.1.1 z.1.2 k
    (by rw [localFamilyChart_target]; exact hz)

#check @localNegativeNativeCoefficient_joint_smooth
#print axioms localNegativeNativeCoefficient_joint_smooth



end IndexTheory.SpinCIndex.ProLocalNativeJointConsumer
