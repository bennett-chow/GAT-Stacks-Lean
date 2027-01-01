import SpinCIndex.evidence.ProLocalSourceParameterConsumer
import SpinCIndex.evidence.ProLocalChartConsumer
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
open IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
namespace IndexTheory.SpinCIndex.ProLocalDiagonalColumnConsumer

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

/-- The actual coefficient's diagonal column is smooth in the center,
in the SAME retained local frame. This composes the jointly smooth source/
output family along the diagonal, including the original moving source. -/
theorem localPositiveCutoffCoefficient_diagonal_model_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) (k : ℕ) (ξ : positiveSpinors) :
    ContMDiff I 𝓘(ℝ, positiveSpinors) ∞
      (fun p : d.centerDomain => localPositiveFrame d p p
        (localPositiveCutoffCoefficient d K (fun _ => ξ) k p p)) := by
  have hdiag (p : d.centerDomain) : ((p : M), (p : M)) ∈ d.outputDomain := by
    have ht := (localFamilyChart d p).map_source (localFamilyChart_center d p).2
    simpa only [(localFamilyChart_center d p).1, localFamilyChart_target, Set.mem_ofPred_eq] using ht
  have hcoeff := (localPositiveCutoffCoefficient_source_smooth d hcov hK k).comp
    ((contMDiff_id.prodMk (contMDiff_const (c := ξ))).prodMk contMDiff_subtype_val)
  have hf := (localPositiveFrame_forward_smooth d).comp
    ((contMDiff_subtype_val.prodMk hcoeff).contMDiffOn (s := Set.univ))
    (fun p _ => hdiag p)
  exact contMDiff_snd.comp (contMDiffOn_univ.mp hf)

#check @localPositiveCutoffCoefficient_diagonal_model_smooth
#print axioms localPositiveCutoffCoefficient_diagonal_model_smooth

/-- The actual coefficient's diagonal column is smooth in the center,
in the SAME retained local frame. This composes the jointly smooth source/
output family along the diagonal, including the original moving source. -/
theorem localNegativeCutoffCoefficient_diagonal_model_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) (k : ℕ) (ξ : negativeSpinors) :
    ContMDiff I 𝓘(ℝ, negativeSpinors) ∞
      (fun p : d.centerDomain => localNegativeFrame d p p
        (localNegativeCutoffCoefficient d K (fun _ => ξ) k p p)) := by
  have hdiag (p : d.centerDomain) : ((p : M), (p : M)) ∈ d.outputDomain := by
    have ht := (localFamilyChart d p).map_source (localFamilyChart_center d p).2
    simpa only [(localFamilyChart_center d p).1, localFamilyChart_target, Set.mem_ofPred_eq] using ht
  have hcoeff := (localNegativeCutoffCoefficient_source_smooth d hcov hK k).comp
    ((contMDiff_id.prodMk (contMDiff_const (c := ξ))).prodMk contMDiff_subtype_val)
  have hf := (localNegativeFrame_forward_smooth d).comp
    ((contMDiff_subtype_val.prodMk hcoeff).contMDiffOn (s := Set.univ))
    (fun p _ => hdiag p)
  exact contMDiff_snd.comp (contMDiffOn_univ.mp hf)

#check @localNegativeCutoffCoefficient_diagonal_model_smooth
#print axioms localNegativeCutoffCoefficient_diagonal_model_smooth

end IndexTheory.SpinCIndex.ProLocalDiagonalColumnConsumer
