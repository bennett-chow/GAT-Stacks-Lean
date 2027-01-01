import IndexTheory.Index.SpinCBundleDiracSmooth4
import IndexTheory.Index.SpinorL2Space4
import IndexTheory.Index.HermitianSectionLocalL2

/-!
# Actual spinor transpose-test graphs and supported local pairings

The original smooth chiral Dirac operators preserve closed support. Against
these operators, the original faithful Riemannian L2 completions carry closed
complex transpose-test graphs, with unique output determined by smooth-test
density. For tests supported inside actual unitary charts, the residual is
exactly the ordinary chart-local L2 pairing.

The transpose graph is named deliberately: identifying it with the weak
extension of the opposite smooth Dirac operator requires Green's identity.
No Green identity, H1 space, distribution regularity or Fredholm claim is
assumed or asserted here. The connection may be any supplied compatible
smooth connection; Levi-Civita specialization remains available separately.
-/

noncomputable section
namespace IndexTheory.Index.Spin4.WeakDirac4
open Bundle MeasureTheory Filter Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionLocalL2
open scoped Manifold ContDiff Topology

section Locality
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

theorem bundleDiracPlus_eq_zero_of_eventually_zero
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hs : ∀ᶠ y in 𝓝 x, s y = 0) : bundleDiracPlus A g q s x = 0 := by
  have hc := A.positiveCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    s.mdifferentiableAt
    (0 : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber).mdifferentiableAt
    Filter.univ_mem hs
  have hz : A.positiveCovariantDerivative s x = 0 := by
    change A.positiveCovariantDerivative s x = A.positiveCovariantDerivative 0 x at hc
    rw [A.positiveCovariantDerivative.zero] at hc
    exact hc
  rw [bundleDiracPlus_selectedFormula, hz]
  change (∑ j : Fin 4, chiralSymbolPlus (EuclideanSpace.single j 1) (0 : positiveSpinors)) =
    (0 : negativeSpinors)
  simp only [map_zero, Finset.sum_const_zero]

theorem bundleDiracMinus_eq_zero_of_eventually_zero
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hs : ∀ᶠ y in 𝓝 x, s y = 0) : bundleDiracMinus A g q s x = 0 := by
  have hc := A.negativeCovariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    s.mdifferentiableAt
    (0 : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber).mdifferentiableAt
    Filter.univ_mem hs
  have hz : A.negativeCovariantDerivative s x = 0 := by
    change A.negativeCovariantDerivative s x = A.negativeCovariantDerivative 0 x at hc
    rw [A.negativeCovariantDerivative.zero] at hc
    exact hc
  rw [bundleDiracMinus_selectedFormula, hz]
  change (∑ j : Fin 4, chiralSymbolMinus (EuclideanSpace.single j 1) (0 : negativeSpinors)) =
    (0 : positiveSpinors)
  simp only [map_zero, Finset.sum_const_zero]

theorem bundleDiracPlus_eq_zero_of_notMem_tsupport
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) {x : M}
    (hx : x ∉ tsupport (fun y => ‖s y‖)) : bundleDiracPlus A g q s x = 0 := by
  apply bundleDiracPlus_eq_zero_of_eventually_zero A g q s
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  exact norm_eq_zero.mp hy

theorem bundleDiracMinus_eq_zero_of_notMem_tsupport
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) {x : M}
    (hx : x ∉ tsupport (fun y => ‖s y‖)) : bundleDiracMinus A g q s x = 0 := by
  apply bundleDiracMinus_eq_zero_of_eventually_zero A g q s
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  exact norm_eq_zero.mp hy

theorem tsupport_bundleDiracPlus_subset
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    tsupport (fun y => ‖bundleDiracPlus A g q s y‖) ⊆ tsupport (fun y => ‖s y‖) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  change ‖bundleDiracPlus A g q s x‖ = 0
  rw [bundleDiracPlus_eq_zero_of_notMem_tsupport A g q s h, norm_zero]

theorem tsupport_bundleDiracMinus_subset
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    tsupport (fun y => ‖bundleDiracMinus A g q s y‖) ⊆ tsupport (fun y => ‖s y‖) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  change ‖bundleDiracMinus A g q s x‖ = 0
  rw [bundleDiracMinus_eq_zero_of_notMem_tsupport A g q s h, norm_zero]

end Locality

section Tests
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual positive smooth Dirac map on the original L2-normed carrier. -/
def positiveTestOperator : PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g :=
  smoothBundleDiracPlus A g q hq R

/-- The actual negative smooth Dirac map on the original L2-normed carrier. -/
def negativeTestOperator : NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g :=
  smoothBundleDiracMinus A g q hq R

/-- Continuous complex-linear residual for one actual negative smooth test. -/
def plusTransposeResidual (φ : NegativeSmoothL2 C g) :
    (PositiveL2Space C g × NegativeL2Space C g) →L[ℂ] ℂ :=
  (innerSL ℂ (positiveSmoothEmbedding C g (negativeTestOperator A g q hq R φ))).comp
      (ContinuousLinearMap.fst ℂ _ _) -
    (innerSL ℂ (negativeSmoothEmbedding C g φ)).comp (ContinuousLinearMap.snd ℂ _ _)

/-- Continuous complex-linear residual for one actual positive smooth test. -/
def minusTransposeResidual (φ : PositiveSmoothL2 C g) :
    (NegativeL2Space C g × PositiveL2Space C g) →L[ℂ] ℂ :=
  (innerSL ℂ (negativeSmoothEmbedding C g (positiveTestOperator A g q hq R φ))).comp
      (ContinuousLinearMap.fst ℂ _ _) -
    (innerSL ℂ (positiveSmoothEmbedding C g φ)).comp (ContinuousLinearMap.snd ℂ _ _)

/-- The transpose-test relation for the actual negative smooth operator. -/
def plusTransposeGraph : Submodule ℂ (PositiveL2Space C g × NegativeL2Space C g) :=
  ⨅ φ : NegativeSmoothL2 C g, (plusTransposeResidual A g q hq R φ).ker

/-- The transpose-test relation for the actual positive smooth operator. -/
def minusTransposeGraph : Submodule ℂ (NegativeL2Space C g × PositiveL2Space C g) :=
  ⨅ φ : PositiveSmoothL2 C g, (minusTransposeResidual A g q hq R φ).ker

theorem mem_plusTransposeGraph (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    (u,v) ∈ plusTransposeGraph A g q hq R ↔
      ∀ φ : NegativeSmoothL2 C g,
        inner ℂ (positiveSmoothEmbedding C g (negativeTestOperator A g q hq R φ)) u =
          inner ℂ (negativeSmoothEmbedding C g φ) v := by
  simp only [plusTransposeGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ φ : NegativeSmoothL2 C g,
    inner ℂ (positiveSmoothEmbedding C g (negativeTestOperator A g q hq R φ)) u -
      inner ℂ (negativeSmoothEmbedding C g φ) v = 0) ↔ _
  simp only [sub_eq_zero]

theorem mem_minusTransposeGraph (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    (u,v) ∈ minusTransposeGraph A g q hq R ↔
      ∀ φ : PositiveSmoothL2 C g,
        inner ℂ (negativeSmoothEmbedding C g (positiveTestOperator A g q hq R φ)) u =
          inner ℂ (positiveSmoothEmbedding C g φ) v := by
  simp only [minusTransposeGraph, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ φ : PositiveSmoothL2 C g,
    inner ℂ (negativeSmoothEmbedding C g (positiveTestOperator A g q hq R φ)) u -
      inner ℂ (positiveSmoothEmbedding C g φ) v = 0) ↔ _
  simp only [sub_eq_zero]

theorem isClosed_plusTransposeGraph :
    IsClosed (plusTransposeGraph A g q hq R : Set (PositiveL2Space C g × NegativeL2Space C g)) := by
  rw [plusTransposeGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => (plusTransposeResidual A g q hq R φ).isClosed_ker

theorem isClosed_minusTransposeGraph :
    IsClosed (minusTransposeGraph A g q hq R : Set (NegativeL2Space C g × PositiveL2Space C g)) := by
  rw [minusTransposeGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => (minusTransposeResidual A g q hq R φ).isClosed_ker

theorem plusTransposeGraph_output_unique
    {u : PositiveL2Space C g} {v w : NegativeL2Space C g}
    (hv : (u,v) ∈ plusTransposeGraph A g q hq R)
    (hw : (u,w) ∈ plusTransposeGraph A g q hq R) : v = w := by
  apply ext_inner_left ℂ
  intro z
  apply isClosed_property (denseRange_negativeSmoothEmbedding C g)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
  intro φ
  exact ((mem_plusTransposeGraph A g q hq R u v).mp hv φ).symm.trans
    ((mem_plusTransposeGraph A g q hq R u w).mp hw φ)

theorem minusTransposeGraph_output_unique
    {u : NegativeL2Space C g} {v w : PositiveL2Space C g}
    (hv : (u,v) ∈ minusTransposeGraph A g q hq R)
    (hw : (u,w) ∈ minusTransposeGraph A g q hq R) : v = w := by
  apply ext_inner_left ℂ
  intro z
  apply isClosed_property (denseRange_positiveSmoothEmbedding C g)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
  intro φ
  exact ((mem_minusTransposeGraph A g q hq R u v).mp hv φ).symm.trans
    ((mem_minusTransposeGraph A g q hq R u w).mp hw φ)

/-- The plus transpose residual is the exact ordinary chart pairing when the
closed support of the negative test lies in both selected unitary charts. -/
theorem plusTransposeResidual_local
    (u : PositiveL2Space C g) (v : NegativeL2Space C g)
    (φ : NegativeSmoothL2 C g) (xPlus xMinus : M)
    (hφPlus : tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) φ x‖) ⊆
      (trivializationAt positiveSpinors C.positiveCore.Fiber xPlus).baseSet)
    (hφMinus : tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) φ x‖) ⊆
      (trivializationAt negativeSpinors C.negativeCore.Fiber xMinus).baseSet) :
    plusTransposeResidual A g q hq R φ (u,v) =
      inner ℂ
        (smoothCoordinates I (riemannianVolumeMeasure I M g) xPlus
          (negativeTestOperator A g q hq R φ))
        (localL2 I (riemannianVolumeMeasure I M g) xPlus u) -
      inner ℂ (smoothCoordinates I (riemannianVolumeMeasure I M g) xMinus φ)
        (localL2 I (riemannianVolumeMeasure I M g) xMinus v) := by
  have hp := inner_localL2_of_supported I (riemannianVolumeMeasure I M g) xPlus u
    (negativeTestOperator A g q hq R φ) (by
      intro x hx
      exact bundleDiracMinus_eq_zero_of_notMem_tsupport A g q
        (toSection I (riemannianVolumeMeasure I M g) φ) (fun h => hx (hφPlus h)))
  have hm := inner_localL2_of_supported I (riemannianVolumeMeasure I M g) xMinus v φ (by
    intro x hx
    apply norm_eq_zero.mp
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y => ‖toSection I (riemannianVolumeMeasure I M g) φ y‖)
      (fun h => hx (hφMinus h)))
  change inner ℂ (positiveSmoothEmbedding C g (negativeTestOperator A g q hq R φ)) u -
    inner ℂ (negativeSmoothEmbedding C g φ) v = _
  exact congrArg₂ (· - ·) hp hm

/-- The opposite chirality has the same exact chart-local transpose residual. -/
theorem minusTransposeResidual_local
    (u : NegativeL2Space C g) (v : PositiveL2Space C g)
    (φ : PositiveSmoothL2 C g) (xMinus xPlus : M)
    (hφMinus : tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) φ x‖) ⊆
      (trivializationAt negativeSpinors C.negativeCore.Fiber xMinus).baseSet)
    (hφPlus : tsupport (fun x => ‖toSection I (riemannianVolumeMeasure I M g) φ x‖) ⊆
      (trivializationAt positiveSpinors C.positiveCore.Fiber xPlus).baseSet) :
    minusTransposeResidual A g q hq R φ (u,v) =
      inner ℂ
        (smoothCoordinates I (riemannianVolumeMeasure I M g) xMinus
          (positiveTestOperator A g q hq R φ))
        (localL2 I (riemannianVolumeMeasure I M g) xMinus u) -
      inner ℂ (smoothCoordinates I (riemannianVolumeMeasure I M g) xPlus φ)
        (localL2 I (riemannianVolumeMeasure I M g) xPlus v) := by
  have hm := inner_localL2_of_supported I (riemannianVolumeMeasure I M g) xMinus u
    (positiveTestOperator A g q hq R φ) (by
      intro x hx
      exact bundleDiracPlus_eq_zero_of_notMem_tsupport A g q
        (toSection I (riemannianVolumeMeasure I M g) φ) (fun h => hx (hφMinus h)))
  have hp := inner_localL2_of_supported I (riemannianVolumeMeasure I M g) xPlus v φ (by
    intro x hx
    apply norm_eq_zero.mp
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y => ‖toSection I (riemannianVolumeMeasure I M g) φ y‖)
      (fun h => hx (hφPlus h)))
  change inner ℂ (negativeSmoothEmbedding C g (positiveTestOperator A g q hq R φ)) u -
    inner ℂ (positiveSmoothEmbedding C g φ) v = _
  exact congrArg₂ (· - ·) hm hp

end Tests
end IndexTheory.Index.Spin4.WeakDirac4
