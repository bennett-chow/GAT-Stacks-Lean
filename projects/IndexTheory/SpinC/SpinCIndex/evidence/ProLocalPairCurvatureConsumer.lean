import SpinCIndex.evidence.ProLocalLCJetConsumer
import SpinCIndex.evidence.ProPairedCurvatureConsumer
import SpinCIndex.evidence.ProLocalIntrinsicJetConsumer
import SpinCIndex.evidence.ProLCSpinCurvatureConsumer
import SpinCIndex.evidence.ProCanonicalModelBasisConsumer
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

/-! The SAME actual paired radial jet and full curvature block, using only
a reindexing of the original Clifford axes. No coefficient is defined by
its curvature value and no linear-trace match replaces an operator match. -/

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
open IndexTheory.SpinCIndex.ProLocalIntrinsicJetConsumer
open IndexTheory.SpinCIndex.ProLocalNormalChartConsumer
open IndexTheory.SpinCIndex.ProLCSpinCurvatureConsumer
open IndexTheory.SpinCIndex.ProCocycleMatrixCurvatureConsumer
open IndexTheory.SpinCIndex.ProLocalLCJetConsumer
open IndexTheory.SpinCIndex.ProCanonicalModelBasisConsumer
open IndexTheory.SpinCIndex.ProPairedCurvatureConsumer
namespace IndexTheory.SpinCIndex.ProLocalPairCurvatureConsumer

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
  {ι : Type*} {C : SpinCCocycle4 I M ι}

variable
  (qGlobal : ι → ∀ y, MetricTangentCoframe g y)
  (hmatch : MatchesMetricCoframes (C := C) g qGlobal)
  (hq : ∀ j, ∀ u : Model4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((qGlobal j y).toContinuousLinearEquiv g).symm u⟩ : TangentBundle I M))
    (C.baseSet j))
  (α : ι → ∀ y : M, TangentSpace I y →L[ℝ] ℂ)
  (hαimag : ∀ j, ∀ y ∈ C.baseSet j, ∀ X : TangentSpace I y, star (α j y X) = -α j y X)
  (hαoverlap : ∀ j k, ∀ y ∈ C.baseSet j ∩ C.baseSet k, ∀ X : TangentSpace I y,
    α k y X = α j y X - (spinCDeterminant (C.transition j k y) : ℂ)⁻¹ *
      mvfderiv I (fun z => (spinCDeterminant (C.transition j k z) : ℂ)) y X)
  (hαsmooth : ∀ (j : ι) (a : Fin 4), ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun y => α j y (((qGlobal j y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)))
    (C.baseSet j))

include hαsmooth
local notation "A₀" => leviCivitaSpinCConnectionForms g qGlobal hmatch hq α hαimag hαoverlap
variable {c : M} (B : DiagonalInverseBranch g hEnorm c) {i : ι}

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
attribute [local instance] originalPositiveRealMetric originalNegativeRealMetric
private local instance : IsContMDiffRiemannianBundle I 1 positiveSpinors C.positiveCore.Fiber := by
  infer_instance
private local instance : IsContMDiffRiemannianBundle I 1 negativeSpinors C.negativeCore.Fiber := by
  infer_instance


/-- The actual finite LC curvature pair, using only a reindexing of the
original Clifford coordinate axes. F retains the original determinant entries. -/
def localLCCurvaturePair (x : M) (F : SpinMatrix)
    (a b : Fin (Module.finrank ℝ Model4)) : OriginalChiralEndPair :=
  let Bt := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal i x)
  let X := spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g Bt) Bt)
    F (originalModelIndex.symm a) (originalModelIndex.symm b)
  (positiveActionMatrixCLM X, negativeActionMatrixCLM X)

/-- The SAME actual paired radial derivative is the half-curvature matrix.
No basis rotation, curvature-by-definition coefficient or pointwise trace match
is substituted for this equality of original complex operators. -/
theorem localPairedComplexColumnField_ordered_jet
    (d : OriginalLocalSpinorData g hEnorm (qGlobal i) B A₀ i)
    (p : d.centerDomain)
    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative (A₀).positiveCovariantDerivative ∞)
    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative (A₀).negativeCovariantDerivative ∞)
    (F : SpinMatrix)
    (hF : ∀ a b : Fin 4, originalDeterminantCartan A₀ i
      (fun y => ((qGlobal i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
      (fun y => ((qGlobal i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single b 1)) p = F a b)
    (a b : Fin (Module.finrank ℝ Model4)) :
    fderiv ℝ (localPairedComplexColumnField d p) 0 (originalModelBasis a) (originalModelBasis b) =
      (1 / 2 : ℝ) • localLCCurvaturePair g qGlobal (i := i) p F a b := by
  obtain ⟨j, rfl⟩ := originalModelIndex.surjective a
  obtain ⟨k, rfl⟩ := originalModelIndex.surjective b
  rw [originalModelBasis_apply, originalModelBasis_apply,
    localPairedComplexColumnField_fderiv d p hcovp hcovn]
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro ξ
    simpa only [localLCCurvaturePair, Equiv.symm_apply_apply, Prod.smul_fst,
      smul_apply] using
      localPositiveComplexColumnField_ordered_jet g hEnorm qGlobal hmatch hq α hαimag hαoverlap
        hαsmooth B d p hcovp F j k (hF j k) ξ
  · apply ContinuousLinearMap.ext
    intro ξ
    simpa only [localLCCurvaturePair, Equiv.symm_apply_apply, Prod.smul_snd,
      smul_apply] using
      localNegativeComplexColumnField_ordered_jet g hEnorm qGlobal hmatch hq α hαimag hαoverlap
        hαsmooth B d p hcovn F j k (hF j k) ξ

omit hαsmooth [I.Boundaryless] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)] in
/-- The constructed curvature pair has the FULL original finite block action,
which is the data needed by the quadratic curvature trace contraction. -/
theorem localLCCurvaturePair_block (x : M) (F : SpinMatrix) (a b : Fin 4) :
    let Bt := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g (qGlobal i x)
    originalChiralAlgebraBlock
      (localLCCurvaturePair g qGlobal (i := i) x F (originalModelIndex a) (originalModelIndex b)) =
      (spinCurvatureOrdered (curvatureCoordinates (metricCurvatureTwoFormMatrixAt g Bt) Bt)
        F a b).toEuclideanLin.toContinuousLinearMap := by
  dsimp only [localLCCurvaturePair, Equiv.symm_apply_apply]
  exact originalChiralAlgebraBlock_spinCurvatureOrdered _ F a b

#check @localLCCurvaturePair
#print localLCCurvaturePair
#print axioms localLCCurvaturePair
#check @localPairedComplexColumnField_ordered_jet
#print axioms localPairedComplexColumnField_ordered_jet
#check @localLCCurvaturePair_block
#print axioms localLCCurvaturePair_block
end IndexTheory.SpinCIndex.ProLocalPairCurvatureConsumer
