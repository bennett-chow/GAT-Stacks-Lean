import IndexTheory.Index.SpinorMixedFrameCutoffVariation4
import IndexTheory.Index.LpPointwiseClosure
import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.HermitianSectionNestedCutoff
import Mathlib.Tactic.Linter

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.SmoothVariationChartAE4
open Bundle Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2
open MetricComplexCotangent MixedFrameCotangent
open VariationCompact4 VariationWeitzenbock4 ZeroOrderH1Four ChartCoefficients4
open scoped Manifold ContDiff Topology

private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι κ : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (Q : MetricCoframeCover g κ)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (β : SmoothRealOneForm (I := I) (M := M))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open MixedFrameCutoffVariation4 BundleCliffordCompatibility4
variable (c b d : M) {χ η : M → ℝ}
  (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (hχc : tsupport χ ⊆ (chartAt H c).source)
  (hχC : tsupport χ ⊆ C.baseSet (C.indexAt b))
  (hχQ : tsupport χ ⊆ Q.baseSet (Q.indexAt d))
  (hηone : ∀ x ∈ tsupport χ, η x = 1)

include hχQ hηone in
/-- For each original smooth coefficient, its genuine L2 variation has the
actual independent-frame Clifford representative on every original L2 spinor. -/
theorem positiveVariationL2_chart_ae (u : PositiveL2Space C g) :
    (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC
      (positiveVariationL2 g q hm hq β u) : EuStd → negativeSpinors) =ᵐ[volume]
    fun y => (Complex.I / 2 : ℂ) • chiralSymbolPlus
      (chartMixedCovector (C := C) g Q q c b d y
        (chartCoordinatesLinear I c d η (Q.fromRealForm β) y))
      (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC u y) := by
  let P := chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC
  let U := chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC
  let R := U.comp (positiveVariationL2 g q hm hq β)
  apply LpPointwiseClosure.ae_eq_of_dense
    (positiveSmoothEmbedding C g) (denseRange_positiveSmoothEmbedding C g)
    P R P.continuous R.continuous
    (fun y v => (Complex.I / 2 : ℂ) • chiralSymbolPlus
      (chartMixedCovector (C := C) g Q q c b d y
        (chartCoordinatesLinear I c d η (Q.fromRealForm β) y)) v) ?_ ?_ u
  · intro y
    exact (positiveCliffordAction _).continuous.const_smul (Complex.I / 2 : ℂ)
  · intro s
    have hin : (P (positiveSmoothEmbedding C g s) : EuStd → positiveSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c b χ (toSection I _ s) := by
      have he := chartL2_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g c b hχ hχc hχC s
      exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
        (fun v : Lp positiveSpinors 2 (volume : Measure EuStd) => v y) he))
        (chartCoordinates_memLp I c b hχ hχc hχC (toSection I _ s)).coeFn_toLp
    have heV := positiveVariationL2_smooth g q hm hq β s
    have he : R (positiveSmoothEmbedding C g s) =
        smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g c b hχ hχc hχC (positiveVariationSmooth g q hm hq β s) :=
      (congrArg U heV).trans (chartL2_smoothEmbedding
        (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g c b hχ hχc hχC (positiveVariationSmooth g q hm hq β s))
    have hout : (R (positiveSmoothEmbedding C g s) : EuStd → negativeSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c b χ (toSection I _ (positiveVariationSmooth g q hm hq β s)) :=
      Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
        (fun v : Lp negativeSpinors 2 (volume : Measure EuStd) => v y) he))
        (chartCoordinates_memLp I c b hχ hχc hχC
          (toSection I _ (positiveVariationSmooth g q hm hq β s))).coeFn_toLp
    filter_upwards [hin,hout] with y hyin hyout
    rw [hyout,hyin]
    exact congrFun (positive_nested_cutoff_identity g Q q hm hq β c b d χ η hχC hχQ hηone s) y

include hχQ hηone in
/-- For each original smooth coefficient, its genuine L2 variation has the
actual independent-frame Clifford representative on every original L2 spinor. -/
theorem negativeVariationL2_chart_ae (u : NegativeL2Space C g) :
    (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC
      (negativeVariationL2 g q hm hq β u) : EuStd → positiveSpinors) =ᵐ[volume]
    fun y => (Complex.I / 2 : ℂ) • chiralSymbolMinus
      (chartMixedCovector (C := C) g Q q c b d y
        (chartCoordinatesLinear I c d η (Q.fromRealForm β) y))
      (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC u y) := by
  let P := chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g c b hχ hχc hχC
  let U := chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g c b hχ hχc hχC
  let R := U.comp (negativeVariationL2 g q hm hq β)
  apply LpPointwiseClosure.ae_eq_of_dense
    (negativeSmoothEmbedding C g) (denseRange_negativeSmoothEmbedding C g)
    P R P.continuous R.continuous
    (fun y v => (Complex.I / 2 : ℂ) • chiralSymbolMinus
      (chartMixedCovector (C := C) g Q q c b d y
        (chartCoordinatesLinear I c d η (Q.fromRealForm β) y)) v) ?_ ?_ u
  · intro y
    exact (negativeCliffordAction _).continuous.const_smul (Complex.I / 2 : ℂ)
  · intro s
    have hin : (P (negativeSmoothEmbedding C g s) : EuStd → negativeSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c b χ (toSection I _ s) := by
      have he := chartL2_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g c b hχ hχc hχC s
      exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
        (fun v : Lp negativeSpinors 2 (volume : Measure EuStd) => v y) he))
        (chartCoordinates_memLp I c b hχ hχc hχC (toSection I _ s)).coeFn_toLp
    have heV := negativeVariationL2_smooth g q hm hq β s
    have he : R (negativeSmoothEmbedding C g s) =
        smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g c b hχ hχc hχC (negativeVariationSmooth g q hm hq β s) :=
      (congrArg U heV).trans (chartL2_smoothEmbedding
        (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g c b hχ hχc hχC (negativeVariationSmooth g q hm hq β s))
    have hout : (R (negativeSmoothEmbedding C g s) : EuStd → positiveSpinors) =ᵐ[volume]
        chartCoordinatesLinear I c b χ (toSection I _ (negativeVariationSmooth g q hm hq β s)) :=
      Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
        (fun v : Lp positiveSpinors 2 (volume : Measure EuStd) => v y) he))
        (chartCoordinates_memLp I c b hχ hχc hχC
          (toSection I _ (negativeVariationSmooth g q hm hq β s))).coeFn_toLp
    filter_upwards [hin,hout] with y hyin hyout
    rw [hyout,hyin]
    exact congrFun (negative_nested_cutoff_identity g Q q hm hq β c b d χ η hχC hχQ hηone s) y

end IndexTheory.Index.Spin4.SmoothVariationChartAE4
#lint- only unusedArguments simpNF synTaut
