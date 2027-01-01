import SpinCIndex.evidence.ProPairedCoefficientConsumer
import SpinCIndex.evidence.ProLocalNormalChartConsumer
import SpinCIndex.evidence.ProNormalLaplacianConsumer
import SpinCIndex.evidence.ProLocalChartConsumer
import IndexTheory.SpinCIndex.ExponentialFrame
import SpinCIndex.evidence.ProFramedSliceConsumer
import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! The retained joint family supplies the SAME native restricted chart.

Exact source/target/inverse/density laws and original-frame equations bridge
the joint recursion to the existing fixed-chart transport engine. -/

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
open DifferentialGeometry.Geometry.Connection
open IndexTheory.SpinCIndex.ProLocalNormalChartConsumer
open IndexTheory.SpinCIndex.ProNormalLaplacianConsumer
open IndexTheory.SpinCIndex.ProPairedCoefficientConsumer
namespace IndexTheory.SpinCIndex.ProLocalColumnFieldConsumer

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

/-- Smooth columns of the SAME retained original radial coframe. -/
theorem localPositiveFrame_columns_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    (ξ : positiveSpinors) :
    ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, (localPositiveFrame d p y).symm ξ⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) (localFamilyChart d p).target :=
  (localPositiveFrame_chart_data d p).1.comp
    (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)

#check @localPositiveFrame_columns_smooth
#print axioms localPositiveFrame_columns_smooth

/-- Smooth columns of the SAME retained original radial coframe. -/
theorem localNegativeFrame_columns_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    (ξ : negativeSpinors) :
    ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, (localNegativeFrame d p y).symm ξ⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) (localFamilyChart d p).target :=
  (localNegativeFrame_chart_data d p).1.comp
    (contMDiffOn_id.prodMk contMDiffOn_const) (fun _ hy => ⟨hy, mem_univ ξ⟩)

#check @localNegativeFrame_columns_smooth
#print axioms localNegativeFrame_columns_smooth

/-- The paired ACTUAL complex connection field in the retained local frames. -/
def localPairedComplexColumnField
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain) :=
  originalPairedComplexColumnField A (localPositiveFrame d p) (localNegativeFrame d p)
    (localFamilyChart d p) (localPositiveFrame_columns_smooth d p)
    (localNegativeFrame_columns_smooth d p)

/-- Radial gauge of the actual retained frames gives zero center connection. -/
theorem localPairedComplexColumnField_zero
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞) :
    localPairedComplexColumnField d p 0 = 0 := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcovp
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcovn
  exact originalPairedComplexColumnField_zero A (localPositiveFrame d p) (localNegativeFrame d p)
    (localFamilyChart d p) (localPositiveFrame_columns_smooth d p)
    (localNegativeFrame_columns_smooth d p) (localFamilyChart_center d p).2
    (localPositiveFrame_chart_data d p).2.2.1 (localNegativeFrame_chart_data d p).2.2.1

#check @localPairedComplexColumnField
#print localPairedComplexColumnField
#print axioms localPairedComplexColumnField
#check @localPairedComplexColumnField_zero
#print axioms localPairedComplexColumnField_zero
end IndexTheory.SpinCIndex.ProLocalColumnFieldConsumer
