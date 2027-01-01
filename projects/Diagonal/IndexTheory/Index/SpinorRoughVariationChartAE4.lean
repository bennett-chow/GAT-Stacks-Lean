import IndexTheory.Index.SpinorSmoothVariationChartAE4
import IndexTheory.Index.LpPointwiseClosure
import IndexTheory.Index.SpinorVariationH3Bound4
import IndexTheory.Index.SpinCBundleCliffordCompatibility4
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.RoughVariationChartAE4
open Bundle Filter Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionChartL2
open MetricComplexCotangent MetricCotangentH3Real SpinorVariationH3Bound4
open VariationCompact4 VariationWeitzenbock4 MixedFrameCutoffVariation4
open BundleCliffordCompatibility4
open scoped Manifold ContDiff Topology ENNReal

private theorem continuous_family_eval
    {X Y Z W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (A : X → (Y →L[ℂ] Z)) (hA : Continuous A) (U : Z →L[ℂ] W) (v : Y) :
    Continuous (fun x : X => U (A x v)) :=
  U.continuous.comp (hA.clm_apply continuous_const)

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {κ ι : Type*} {C : SpinCCocycle4 I M κ}
  {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance originalCoefficientModule :
    Module ℝ (realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) :=
  (realH3InnerProductSpace Q ρ a₀ b₀ ha₀ hb₀).toNormedSpace.toModule
private local instance originalCoefficientNormedSpace :
    NormedSpace ℝ (realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) :=
  (realH3InnerProductSpace Q ρ a₀ b₀ ha₀ hb₀).toNormedSpace
private local instance originalCoefficientSMul :
    SMul ℝ (realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) :=
  (originalCoefficientModule Q ρ a₀ b₀ ha₀ hb₀).toDistribMulAction.toMulAction.toSemigroupAction.toSMul
private local instance originalCoefficientBoundedSMul :
    IsBoundedSMul ℝ (realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) :=
  @NormedSpace.toIsBoundedSMul ℝ _ _ _ (originalCoefficientNormedSpace Q ρ a₀ b₀ ha₀ hb₀)

variable (c b d : M) {χ η : M → ℝ}
  (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hχc : tsupport χ ⊆ (chartAt H c).source)
  (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
  (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
  (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
  (hηc : tsupport η ⊆ (chartAt H c).source)
  (hηQ : tsupport η ⊆ Q.baseSet (Q.indexAt d))
  (hηone : ∀ x ∈ tsupport χ, η x = 1)

section CoefficientSmooth
private local instance originalComplexH3NormedGroup :
    NormedAddCommGroup (ComplexH3 Q ρ a₀ b₀ ha₀ hb₀) := inferInstance
private local instance originalCoefficientNormedGroup :
    NormedAddCommGroup (realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) := inferInstance
private local instance originalCoefficientL2NormedGroup :
    NormedAddCommGroup (L2Space (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g)) :=
  l2NormedAddCommGroup (F := C4) (V := Q.complexCore.Fiber) I (riemannianVolumeMeasure I M g)
private local instance originalCoefficientL2NormedSpace :
    NormedSpace ℂ (L2Space (F := C4) (V := Q.complexCore.Fiber)
      I (riemannianVolumeMeasure I M g)) :=
  (l2InnerProductSpace (F := C4) (V := Q.complexCore.Fiber)
    I (riemannianVolumeMeasure I M g)).toNormedSpace


omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem coefficient_chart_smooth_ae
    (β : SmoothRealOneForm (I := I) (M := M)) :
    (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ
      (HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a₀ b₀ ha₀ hb₀ (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀ β).1) : EuStd → C4) =ᵐ[volume]
        chartCoordinatesLinear I c d η (Q.fromRealForm β) := by
  have hi := HermitianSectionH3.inclusion_smoothEmbedding (F := C4)
    (V := Q.complexCore.Fiber) I g ρ a₀ b₀ ha₀ hb₀ (Q.fromRealForm β)
  have he := (congrArg (chartL2 (F := C4) (V := Q.complexCore.Fiber)
    I g c d hη hηc hηQ) hi).trans
    (chartL2_smoothEmbedding (F := C4) (V := Q.complexCore.Fiber)
      I g c d hη hηc hηQ (Q.fromRealForm β))
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
    (fun v : Lp C4 2 (volume : Measure EuStd) => v y) he))
    (chartCoordinates_memLp I c d hη hηc hηQ (Q.fromRealForm β)).coeFn_toLp
end CoefficientSmooth

include hχQ hηone in
/-- The actual completed real-H3 variation agrees AE with the genuine mixed-frame
half-Clifford product on every original L2 spinor. Product L2 membership is derived. -/
theorem positiveVariationH3_chart_ae
    (β₀ : realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) (u : PositiveL2Space C g) :
    (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC
      (positiveVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq β₀ u) : EuStd → negativeSpinors) =ᵐ[volume]
    fun y => (Complex.I / 2 : ℂ) • chiralSymbolPlus
      (chartMixedCovector (C := C) g Q q c b d y
        (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ
          (HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber)
            I g ρ a₀ b₀ ha₀ hb₀ β₀.1) y))
      (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC u y) := by
  let P := fun z : realH3Subspace Q ρ a₀ b₀ ha₀ hb₀ =>
    chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ
      (HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a₀ b₀ ha₀ hb₀ z.1)
  let T := chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC
  let U := chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC
  let R := fun z : realH3Subspace Q ρ a₀ b₀ ha₀ hb₀ =>
    U (positiveVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq z u)
  have hP : Continuous P :=
    (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ).continuous.comp
      ((HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a₀ b₀ ha₀ hb₀).continuous.comp continuous_subtype_val)
  have hR : Continuous R := by
    exact @continuous_family_eval
      (realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) (PositiveL2Space C g) (NegativeL2Space C g)
      (Lp negativeSpinors 2 (volume : Measure EuStd))
      _ _ (l2InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I (riemannianVolumeMeasure I M g)).toNormedSpace
      _ (l2InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I (riemannianVolumeMeasure I M g)).toNormedSpace _ _
      (positiveVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq)
      (positiveVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq).continuous U u
  apply LpPointwiseClosure.ae_eq_of_dense
    (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀) (denseRange_realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀)
    P R hP hR
    (fun y z => (Complex.I / 2 : ℂ) • chiralSymbolPlus
      (chartMixedCovector (C := C) g Q q c b d y z) (T u y)) ?_ ?_ β₀
  · intro y
    exact ((positiveCliffordAction.continuous.comp
      (chartMixedCovector (C := C) g Q q c b d y).continuous).clm_apply
      continuous_const).const_smul (Complex.I / 2 : ℂ)
  · intro β
    have hc : (P (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀ β) : EuStd → C4) =ᵐ[volume]
        chartCoordinatesLinear I c d η (Q.fromRealForm β) :=
      coefficient_chart_smooth_ae Q ρ a₀ b₀ ha₀ hb₀ c d hη hηc hηQ β
    have he : R (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀ β) = U (positiveVariationL2 g q hm hq β u) :=
      congrArg (fun A => U (A u)) (positiveVariationH3_smooth Q ρ a₀ b₀ ha₀ hb₀ q hm hq β)
    have hv : (R (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀ β) : EuStd → negativeSpinors) =ᵐ[volume]
        fun y => (Complex.I / 2 : ℂ) • chiralSymbolPlus
          (chartMixedCovector (C := C) g Q q c b d y
            (chartCoordinatesLinear I c d η (Q.fromRealForm β) y)) (T u y) :=
      Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
        (fun v : Lp negativeSpinors 2 (volume : Measure EuStd) => v y) he))
        (SmoothVariationChartAE4.positiveVariationL2_chart_ae
          g Q q hm hq β c b d hχ hχc hχC hχQ hηone u)
    filter_upwards [hc,hv] with y hyc hyv
    exact hyv.trans (congrArg (fun z : C4 => (Complex.I / 2 : ℂ) •
      chiralSymbolPlus (chartMixedCovector (C := C) g Q q c b d y z) (T u y)) hyc.symm)

include hχQ hηone in
/-- The actual completed real-H3 variation agrees AE with the genuine mixed-frame
half-Clifford product on every original L2 spinor. Product L2 membership is derived. -/
theorem negativeVariationH3_chart_ae
    (β₀ : realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) (u : NegativeL2Space C g) :
    (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC
      (negativeVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq β₀ u) : EuStd → positiveSpinors) =ᵐ[volume]
    fun y => (Complex.I / 2 : ℂ) • chiralSymbolMinus
      (chartMixedCovector (C := C) g Q q c b d y
        (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ
          (HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber)
            I g ρ a₀ b₀ ha₀ hb₀ β₀.1) y))
      (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC u y) := by
  let P := fun z : realH3Subspace Q ρ a₀ b₀ ha₀ hb₀ =>
    chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ
      (HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a₀ b₀ ha₀ hb₀ z.1)
  let T := chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC
  let U := chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC
  let R := fun z : realH3Subspace Q ρ a₀ b₀ ha₀ hb₀ =>
    U (negativeVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq z u)
  have hP : Continuous P :=
    (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hηc hηQ).continuous.comp
      ((HermitianSectionH3.inclusion (F := C4) (V := Q.complexCore.Fiber)
        I g ρ a₀ b₀ ha₀ hb₀).continuous.comp continuous_subtype_val)
  have hR : Continuous R := by
    exact @continuous_family_eval
      (realH3Subspace Q ρ a₀ b₀ ha₀ hb₀) (NegativeL2Space C g) (PositiveL2Space C g)
      (Lp positiveSpinors 2 (volume : Measure EuStd))
      _ _ (l2InnerProductSpace (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I (riemannianVolumeMeasure I M g)).toNormedSpace
      _ (l2InnerProductSpace (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I (riemannianVolumeMeasure I M g)).toNormedSpace _ _
      (negativeVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq)
      (negativeVariationH3 Q ρ a₀ b₀ ha₀ hb₀ q hm hq).continuous U u
  apply LpPointwiseClosure.ae_eq_of_dense
    (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀) (denseRange_realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀)
    P R hP hR
    (fun y z => (Complex.I / 2 : ℂ) • chiralSymbolMinus
      (chartMixedCovector (C := C) g Q q c b d y z) (T u y)) ?_ ?_ β₀
  · intro y
    exact ((negativeCliffordAction.continuous.comp
      (chartMixedCovector (C := C) g Q q c b d y).continuous).clm_apply
      continuous_const).const_smul (Complex.I / 2 : ℂ)
  · intro β
    have hc : (P (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀ β) : EuStd → C4) =ᵐ[volume]
        chartCoordinatesLinear I c d η (Q.fromRealForm β) :=
      coefficient_chart_smooth_ae Q ρ a₀ b₀ ha₀ hb₀ c d hη hηc hηQ β
    have he : R (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀ β) = U (negativeVariationL2 g q hm hq β u) :=
      congrArg (fun A => U (A u)) (negativeVariationH3_smooth Q ρ a₀ b₀ ha₀ hb₀ q hm hq β)
    have hv : (R (realSmoothH3 Q ρ a₀ b₀ ha₀ hb₀ β) : EuStd → positiveSpinors) =ᵐ[volume]
        fun y => (Complex.I / 2 : ℂ) • chiralSymbolMinus
          (chartMixedCovector (C := C) g Q q c b d y
            (chartCoordinatesLinear I c d η (Q.fromRealForm β) y)) (T u y) :=
      Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
        (fun v : Lp positiveSpinors 2 (volume : Measure EuStd) => v y) he))
        (SmoothVariationChartAE4.negativeVariationL2_chart_ae
          g Q q hm hq β c b d hχ hχc hχC hχQ hηone u)
    filter_upwards [hc,hv] with y hyc hyv
    exact hyv.trans (congrArg (fun z : C4 => (Complex.I / 2 : ℂ) •
      chiralSymbolMinus (chartMixedCovector (C := C) g Q q c b d y z) (T u y)) hyc.symm)

end IndexTheory.Index.Spin4.RoughVariationChartAE4
#lint- only unusedArguments simpNF synTaut
