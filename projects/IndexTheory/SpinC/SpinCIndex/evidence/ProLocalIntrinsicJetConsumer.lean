import SpinCIndex.evidence.ProLocalCurvatureConsumer
import SpinCIndex.evidence.ProLocalModelCoefficientConsumer
import SpinCIndex.evidence.ProLocalColumnFieldConsumer
import SpinCIndex.evidence.ProLocalLaplacianConsumer
import SpinCIndex.evidence.ProActualDensityTraceConsumer
import SpinCIndex.evidence.ProLocalLeadingCoefficientConsumer
import SpinCIndex.evidence.ProLocalComplexCoefficientConsumer
import SpinCIndex.evidence.ProLocalDiagonalColumnConsumer
import IndexTheory.SpinCIndex.FiberKernelTrace
import IndexTheory.SpinCIndex.ComplexOperatorRegularity
import SpinCIndex.evidence.ProLocalNativeCoefficientConsumer
import SpinCIndex.evidence.ProComplexConnectionConsumer
import IndexTheory.SpinCIndex.ComplexHeatCoefficient
import SpinCIndex.evidence.ProLocalChartConsumer
import SpinCIndex.evidence.ProLocalCoefficientDataConsumer
import IndexTheory.SpinCIndex.ExponentialCoefficientTransport
import IndexTheory.SpinCIndex.TransportCoefficientLocality
import SpinCIndex.evidence.ProFramedSliceConsumer
import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! The actual radial connection first derivative equals half its ORIGINAL
intrinsic curvature. The paired derivative retains both complex operator
carriers while differentiation is over the real base. -/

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
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProLocalComplexCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalDiagonalColumnConsumer
open IndexTheory.SpinCIndex.ProLocalLeadingCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalModelCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalColumnFieldConsumer
open IndexTheory.SpinCIndex.ProLocalLaplacianConsumer
open IndexTheory.SpinCIndex.ProActualDensityTraceConsumer
open IndexTheory.SpinCIndex.ProChiralAlgebraConsumer
open IndexTheory.SpinCIndex.ProPairedCoefficientConsumer
open IndexTheory.SpinCIndex.ProHermitianMetricConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionFieldConsumer
open IndexTheory.SpinCIndex.ProLocalCurvatureConsumer
open DifferentialGeometry.Geometry.Curvature
namespace IndexTheory.SpinCIndex.ProLocalIntrinsicJetConsumer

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

local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y

private local instance : NormedSpace ℝ positiveSpinors :=
  InnerProductSpace.toNormedSpace
private local instance : ∀ x, NormedSpace ℝ (C.positiveCore.Fiber x) := fun _ =>
  InnerProductSpace.toNormedSpace
private local instance : NormedSpace ℝ negativeSpinors :=
  InnerProductSpace.toNormedSpace
private local instance : ∀ x, NormedSpace ℝ (C.negativeCore.Fiber x) := fun _ =>
  InnerProductSpace.toNormedSpace
private local instance : NormedAddCommGroup (positiveSpinors →L[ℂ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℂ)
private local instance : NormedSpace ℝ (positiveSpinors →L[ℂ] positiveSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := positiveSpinors) (F := positiveSpinors) (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ)
private local instance : AddCommMonoid (positiveSpinors →L[ℂ] positiveSpinors) :=
  (inferInstance : NormedAddCommGroup (positiveSpinors →L[ℂ] positiveSpinors)).toAddCommGroup.toAddCommMonoid
private local instance : NormedAddCommGroup (negativeSpinors →L[ℂ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℂ)
private local instance : NormedSpace ℝ (negativeSpinors →L[ℂ] negativeSpinors) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := negativeSpinors) (F := negativeSpinors) (σ₁₂ := RingHom.id ℂ) (𝕜' := ℝ)
private local instance : AddCommMonoid (negativeSpinors →L[ℂ] negativeSpinors) :=
  (inferInstance : NormedAddCommGroup (negativeSpinors →L[ℂ] negativeSpinors)).toAddCommGroup.toAddCommMonoid
private local instance : NormedAddCommGroup OriginalChiralEndPair :=
  @NonUnitalNormedRing.toNormedAddCommGroup OriginalChiralEndPair
    (inferInstance : NonUnitalNormedRing OriginalChiralEndPair)
private local instance : NormedSpace ℝ OriginalChiralEndPair :=
  NormedAlgebra.toNormedSpace OriginalChiralEndPair
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℝ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℝ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := positiveSpinors →L[ℂ] positiveSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℝ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℝ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors)) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := negativeSpinors →L[ℂ] negativeSpinors) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : NormedAddCommGroup (Model4 →L[ℝ] OriginalChiralEndPair) := by
  with_reducible exact ContinuousLinearMap.toNormedAddCommGroup (E := Model4) (F := OriginalChiralEndPair) (σ₁₂ := RingHom.id ℝ)
private local instance : NormedSpace ℝ (Model4 →L[ℝ] OriginalChiralEndPair) := by
  with_reducible exact ContinuousLinearMap.toNormedSpace (E := Model4) (F := OriginalChiralEndPair) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)
private local instance : IsBoundedSMul ℝ (Model4 →L[ℝ] OriginalChiralEndPair) :=
  NormedSpace.toIsBoundedSMul
private local instance : ContinuousSMul ℝ (Model4 →L[ℝ] OriginalChiralEndPair) :=
  IsBoundedSMul.continuousSMul
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric
private local instance : IsContMDiffRiemannianBundle I 1 positiveSpinors C.positiveCore.Fiber := by
  infer_instance
private local instance : IsContMDiffRiemannianBundle I 1 negativeSpinors C.negativeCore.Fiber := by
  infer_instance

/-- The first jet of the SAME actual complex connection is one half its
original intrinsic positive curvature in the SAME radial coframe and chart. -/
theorem localPositiveComplexColumnField_intrinsic_jet
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (v w : Model4) (ξ : positiveSpinors) :
    fderiv ℝ (originalPositiveComplexColumnField A (localPositiveFrame d p)
      (localFamilyChart d p) (localPositiveFrame_columns_smooth d p)) 0 v w ξ =
      (1 / 2 : ℝ) • localPositiveFrame d p (localFamilyChart d p 0)
        (riemannOp A.positiveCovariantDerivative (localFamilyChart d p 0)
          (coordinateVectorField (localFamilyChart d p) v (localFamilyChart d p 0))
          (coordinateVectorField (localFamilyChart d p) w (localFamilyChart d p 0))
          ((localPositiveFrame d p (localFamilyChart d p 0)).symm ξ)) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  have hzero := (localFamilyChart_center d p).2
  have hx := (localFamilyChart d p).map_source hzero
  have hc := intrinsic_curvature_eq_local A.positiveCovariantDerivative
    (localFamilyChart d p).open_target hx
    (coordinateVectorField_contMDiffOn (localFamilyChart d p) v)
    (coordinateVectorField_contMDiffOn (localFamilyChart d p) w)
    (localPositiveFrame_columns_smooth d p ξ)
  simp only [riemannSec,
    coordinateVectorField_lieBracket_eq_zero (localFamilyChart d p) v w hx,
    map_zero, sub_zero] at hc
  have hj := originalPositiveComplexColumnField_first_jet A (localPositiveFrame d p)
    (localFamilyChart d p) (localPositiveFrame_columns_smooth d p) hzero
    (localPositiveFrame_chart_data d p).2.2.1 v w ξ
  dsimp only at hj
  exact hj.trans (congrArg
    (fun η : C.positiveCore.Fiber (localFamilyChart d p 0) =>
      (1 / 2 : ℝ) • localPositiveFrame d p (localFamilyChart d p 0) η) hc.symm)

#check @localPositiveComplexColumnField_intrinsic_jet
#print axioms localPositiveComplexColumnField_intrinsic_jet

/-- The first jet of the SAME actual complex connection is one half its
original intrinsic negative curvature in the SAME radial coframe and chart. -/
theorem localNegativeComplexColumnField_intrinsic_jet
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (v w : Model4) (ξ : negativeSpinors) :
    fderiv ℝ (originalNegativeComplexColumnField A (localNegativeFrame d p)
      (localFamilyChart d p) (localNegativeFrame_columns_smooth d p)) 0 v w ξ =
      (1 / 2 : ℝ) • localNegativeFrame d p (localFamilyChart d p 0)
        (riemannOp A.negativeCovariantDerivative (localFamilyChart d p 0)
          (coordinateVectorField (localFamilyChart d p) v (localFamilyChart d p 0))
          (coordinateVectorField (localFamilyChart d p) w (localFamilyChart d p 0))
          ((localNegativeFrame d p (localFamilyChart d p 0)).symm ξ)) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  have hzero := (localFamilyChart_center d p).2
  have hx := (localFamilyChart d p).map_source hzero
  have hc := intrinsic_curvature_eq_local A.negativeCovariantDerivative
    (localFamilyChart d p).open_target hx
    (coordinateVectorField_contMDiffOn (localFamilyChart d p) v)
    (coordinateVectorField_contMDiffOn (localFamilyChart d p) w)
    (localNegativeFrame_columns_smooth d p ξ)
  simp only [riemannSec,
    coordinateVectorField_lieBracket_eq_zero (localFamilyChart d p) v w hx,
    map_zero, sub_zero] at hc
  have hj := originalNegativeComplexColumnField_first_jet A (localNegativeFrame d p)
    (localFamilyChart d p) (localNegativeFrame_columns_smooth d p) hzero
    (localNegativeFrame_chart_data d p).2.2.1 v w ξ
  dsimp only at hj
  exact hj.trans (congrArg
    (fun η : C.negativeCore.Fiber (localFamilyChart d p 0) =>
      (1 / 2 : ℝ) • localNegativeFrame d p (localFamilyChart d p 0) η) hc.symm)

#check @localNegativeComplexColumnField_intrinsic_jet
#print axioms localNegativeComplexColumnField_intrinsic_jet

/-- Real differentiation of the SAME original paired connection splits
into the two unchanged complex chiral derivatives. -/
theorem localPairedComplexColumnField_fderiv
    (d : OriginalLocalSpinorData g hEnorm q B A i) (p : d.centerDomain)
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    (v w : Model4) :
    fderiv ℝ (localPairedComplexColumnField d p) 0 v w =
      ((fderiv ℝ (originalPositiveComplexColumnField A (localPositiveFrame d p)
          (localFamilyChart d p) (localPositiveFrame_columns_smooth d p)) 0 v) w,
       (fderiv ℝ (originalNegativeComplexColumnField A (localNegativeFrame d p)
          (localFamilyChart d p) (localNegativeFrame_columns_smooth d p)) 0 v) w) := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcovp
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcovn
  let T : ((Model4 →L[ℝ] (positiveSpinors →L[ℂ] positiveSpinors)) ×
      (Model4 →L[ℝ] (negativeSpinors →L[ℂ] negativeSpinors))) →L[ℝ]
      (Model4 →L[ℝ] OriginalChiralEndPair) := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := Model4)
    (F := positiveSpinors →L[ℂ] positiveSpinors) (G := negativeSpinors →L[ℂ] negativeSpinors) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hp := (originalPositiveComplexColumnField_contDiffAt A (localPositiveFrame d p)
    (localFamilyChart d p) (localPositiveFrame_columns_smooth d p)
      (localFamilyChart_center d p).2).differentiableAt (by simp)
  have hn := (originalNegativeComplexColumnField_contDiffAt A (localNegativeFrame d p)
    (localFamilyChart d p) (localNegativeFrame_columns_smooth d p)
      (localFamilyChart_center d p).2).differentiableAt (by simp)
  have hT : HasFDerivAt T T (originalPositiveComplexColumnField A (localPositiveFrame d p)
    (localFamilyChart d p) (localPositiveFrame_columns_smooth d p) 0,
      originalNegativeComplexColumnField A (localNegativeFrame d p)
        (localFamilyChart d p) (localNegativeFrame_columns_smooth d p) 0) := T.hasFDerivAt
  have hd := (hT.comp 0 (hp.hasFDerivAt.prodMk hn.hasFDerivAt)).fderiv
  exact congrArg (fun L : Model4 →L[ℝ] (Model4 →L[ℝ] OriginalChiralEndPair) => L v w) hd

#check @localPairedComplexColumnField_fderiv
#print axioms localPairedComplexColumnField_fderiv
end IndexTheory.SpinCIndex.ProLocalIntrinsicJetConsumer
