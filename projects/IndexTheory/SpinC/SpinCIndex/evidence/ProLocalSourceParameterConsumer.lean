import SpinCIndex.evidence.ProLocalCoefficientDataConsumer
import SpinCIndex.evidence.ProCoefficientSourceParameterConsumer

/-! Original source-vector parameter in the same local heat coefficients. -/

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
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProCutoffCoefficientConsumer
open IndexTheory.SpinCIndex.ProOpenRecursionConsumer
open IndexTheory.SpinCIndex.ProCoefficientSourceParameterConsumer
namespace IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer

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

/-- Joint regularity includes the actual source vector, as required for
compact estimates on its unit ball. All coordinates, frames and cutoffs are
those of the SAME retained original local package. -/
theorem localPositiveCutoffCoefficient_source_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, positiveSpinors)).prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : (d.centerDomain × positiveSpinors) × M =>
        (⟨z.2, localPositiveCutoffCoefficient d K (fun _ => z.1.2) k z.1.1 z.2⟩ :
          TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  obtain ⟨hW, hΦS, hψS, hJS, hJposS, hΦW, hψU⟩ :=
    openCenter_recursion_geometry d.centerDomain
      ⟨Metric.ball (0 : Model4) (4 * d.radius), Metric.isOpen_ball⟩ d.outputDomain
      (fun p => framedSlice g hEnorm q B p)
      (fun p y => (framedBranchInverse g hEnorm q B (p, y)).2)
      (fun p v => framedDensity g hEnorm q B (p, v))
      d.forward_smooth d.density_smooth d.density_positive d.inverse d.inverse_smooth
      (fun z => (congrArg Prod.snd (d.inverse_eq z)).symm)
      (fun p v => (d.inverse_left (p, v)).choose)
  refine originalPositiveCutoffCoefficient_source_smooth (IP := I)
    (Φ := fun p : d.centerDomain => framedSlice g hEnorm q B p)
    (Ψ := fun p y => (framedBranchInverse g hEnorm q B ((p : M), y)).2)
    (J := fun p v => framedDensity g hEnorm q B ((p : M), v))
    A g hcov hK (fun p y => (localPositiveFrame d p y).toContinuousLinearEquiv)
    Metric.isOpen_ball d.source_star hW hΦS hψS hJS hJposS hΦW hψU ?_ ?_
    d.cutoff d.cutoff_smooth.contMDiffOn d.cutoff_domain k
  · exact (localPositiveFrame_forward_smooth d).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)
  · exact (localPositiveFrame_inverse_smooth d).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)

#check @localPositiveCutoffCoefficient_source_smooth
#print axioms localPositiveCutoffCoefficient_source_smooth

/-- Joint regularity includes the actual source vector, as required for
compact estimates on its unit ball. All coordinates, frames and cutoffs are
those of the SAME retained original local package. -/
theorem localNegativeCutoffCoefficient_source_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) :
    ContMDiff ((I.prod 𝓘(ℝ, negativeSpinors)).prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : (d.centerDomain × negativeSpinors) × M =>
        (⟨z.2, localNegativeCutoffCoefficient d K (fun _ => z.1.2) k z.1.1 z.2⟩ :
          TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  obtain ⟨hW, hΦS, hψS, hJS, hJposS, hΦW, hψU⟩ :=
    openCenter_recursion_geometry d.centerDomain
      ⟨Metric.ball (0 : Model4) (4 * d.radius), Metric.isOpen_ball⟩ d.outputDomain
      (fun p => framedSlice g hEnorm q B p)
      (fun p y => (framedBranchInverse g hEnorm q B (p, y)).2)
      (fun p v => framedDensity g hEnorm q B (p, v))
      d.forward_smooth d.density_smooth d.density_positive d.inverse d.inverse_smooth
      (fun z => (congrArg Prod.snd (d.inverse_eq z)).symm)
      (fun p v => (d.inverse_left (p, v)).choose)
  refine originalNegativeCutoffCoefficient_source_smooth (IP := I)
    (Φ := fun p : d.centerDomain => framedSlice g hEnorm q B p)
    (Ψ := fun p y => (framedBranchInverse g hEnorm q B ((p : M), y)).2)
    (J := fun p v => framedDensity g hEnorm q B ((p : M), v))
    A g hcov hK (fun p y => (localNegativeFrame d p y).toContinuousLinearEquiv)
    Metric.isOpen_ball d.source_star hW hΦS hψS hJS hJposS hΦW hψU ?_ ?_
    d.cutoff d.cutoff_smooth.contMDiffOn d.cutoff_domain k
  · exact (localNegativeFrame_forward_smooth d).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)
  · exact (localNegativeFrame_inverse_smooth d).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)

#check @localNegativeCutoffCoefficient_source_smooth
#print axioms localNegativeCutoffCoefficient_source_smooth

end IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
