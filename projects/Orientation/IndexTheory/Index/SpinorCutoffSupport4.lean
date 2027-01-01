import IndexTheory.Index.SpinorWeakLocalization4
import IndexTheory.Index.SpinorWeakChartSummands4

/-! Support expressed as being fixed by a larger actual smooth cutoff on the
original completed section spaces. The proof uses original smooth density,
the actual Clifford symbol, and the vanishing of dχ off tsupport χ.
No measurable-section reconstruction or weak regularity is assumed. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.CutoffSupport4
open Bundle Filter Set MeasureTheory
open HermitianSectionL2 HermitianScalarMultiplier
open scoped Manifold ContDiff Topology

section Scalar
variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  {χ η : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
  (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)

omit [UnitaryAtlas F V] [BorelSpace M] [CompactSpace M] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] in
/-- A larger cutoff equal to one on the smaller cutoff's support fixes the
actual smooth multiplication. -/
theorem smoothMultiplier_fixed (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : SmoothL2 (F := F) (V := V) I μ) :
    smoothMultiplier I μ hη (smoothMultiplier I μ hχ s) = smoothMultiplier I μ hχ s := by
  apply ContMDiffSection.ext
  intro x
  change η x • (χ x • toSection I μ s x) = χ x • toSection I μ s x
  by_cases hx : x ∈ tsupport χ
  · rw [he x hx, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, smul_zero]

/-- The same fixed-cutoff identity holds on the ORIGINAL L2 completion. -/
theorem multiplierL2_fixed (he : ∀ x ∈ tsupport χ, η x = 1)
    (u : L2Space (F := F) (V := V) I μ) :
    multiplierL2 I μ hη (multiplierL2 I μ hχ u) = multiplierL2 I μ hχ u := by
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq ((multiplierL2 I μ hη).continuous.comp (multiplierL2 I μ hχ).continuous)
      (multiplierL2 I μ hχ).continuous)
  intro s
  simp only [Function.comp_apply, multiplierL2_smooth, smoothMultiplier_fixed I μ hχ hη he]
end Scalar

section Chiral
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open Spin4 Spin4.WeakLocalization4 Spin4.WeakChartSummands4 Spin4.WeakDirac4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {χ η : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
  (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual smooth positive Clifford correction vanishes outside the
smaller cutoff's support, hence is fixed by the larger scalar cutoff. -/
theorem positiveCutoffSymbolSmooth_fixed (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : PositiveSmoothL2 C g) :
    smoothMultiplier I (riemannianVolumeMeasure I M g) hη
      (positiveCutoffSymbolSmooth g q hm hq hχ s) =
      positiveCutoffSymbolSmooth g q hm hq hχ s := by
  apply ContMDiffSection.ext
  intro x
  change toSection I (riemannianVolumeMeasure I M g)
    (smoothMultiplier I (riemannianVolumeMeasure I M g) hη
      (positiveCutoffSymbolSmooth g q hm hq hχ s)) x =
    toSection I (riemannianVolumeMeasure I M g) (positiveCutoffSymbolSmooth g q hm hq hχ s) x
  rw [smoothMultiplier_apply, positiveCutoffSymbolSmooth_apply]
  by_cases hx : x ∈ tsupport χ
  · rw [he x hx, one_smul]
  · rw [mvfderiv_eq_zero_of_notMem_tsupport hx]
    have hz : bundleSymbolPlus (C := C) g q x 0
        (toSection I (riemannianVolumeMeasure I M g) s x) = 0 := by
      apply Subtype.ext
      change fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
        (metricCovectorSharp g x 0))
        ((show positiveSpinors from toSection I (riemannianVolumeMeasure I M g) s x) : SpinorFiber) = 0
      simp [metricCovectorSharp, fiberSymbol, cliffordSymbol]
    rw [hz, smul_zero]

/-- The actual bounded positive Clifford correction is fixed on the same
original L2 carrier, by dense smooth agreement. -/
theorem positiveCutoffSymbolL2_fixed (he : ∀ x ∈ tsupport χ, η x = 1)
    (u : PositiveL2Space C g) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (positiveCutoffSymbolL2 g q hm hq hχ u) =
      positiveCutoffSymbolL2 g q hm hq hχ u := by
  apply isClosed_property (denseRange_positiveSmoothEmbedding C g)
    (isClosed_eq ((multiplierL2 I (riemannianVolumeMeasure I M g) hη).continuous.comp
      (positiveCutoffSymbolL2 g q hm hq hχ).continuous)
      (positiveCutoffSymbolL2 g q hm hq hχ).continuous)
  intro s
  simp only [Function.comp_apply, positiveCutoffSymbolL2_smooth]
  change multiplierL2 I (riemannianVolumeMeasure I M g) hη
    (smoothEmbedding I (riemannianVolumeMeasure I M g) _) = _
  rw [multiplierL2_smooth, positiveCutoffSymbolSmooth_fixed g q hm hq hχ hη he]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same genuine support argument for the opposite smooth symbol. -/
theorem negativeCutoffSymbolSmooth_fixed (he : ∀ x ∈ tsupport χ, η x = 1)
    (s : NegativeSmoothL2 C g) :
    smoothMultiplier I (riemannianVolumeMeasure I M g) hη
      (negativeCutoffSymbolSmooth g q hm hq hχ s) =
      negativeCutoffSymbolSmooth g q hm hq hχ s := by
  apply ContMDiffSection.ext
  intro x
  change toSection I (riemannianVolumeMeasure I M g)
    (smoothMultiplier I (riemannianVolumeMeasure I M g) hη
      (negativeCutoffSymbolSmooth g q hm hq hχ s)) x =
    toSection I (riemannianVolumeMeasure I M g) (negativeCutoffSymbolSmooth g q hm hq hχ s) x
  rw [smoothMultiplier_apply, negativeCutoffSymbolSmooth_apply]
  by_cases hx : x ∈ tsupport χ
  · rw [he x hx, one_smul]
  · rw [mvfderiv_eq_zero_of_notMem_tsupport hx]
    have hz : bundleSymbolMinus (C := C) g q x 0
        (toSection I (riemannianVolumeMeasure I M g) s x) = 0 := by
      apply Subtype.ext
      change fiberSymbol ((q (C.indexAt x) x).toContinuousLinearEquiv g
        (metricCovectorSharp g x 0))
        ((show negativeSpinors from toSection I (riemannianVolumeMeasure I M g) s x) : SpinorFiber) = 0
      simp [metricCovectorSharp, fiberSymbol, cliffordSymbol]
    rw [hz, smul_zero]

/-- The opposite correction is fixed on the same original L2 carrier. -/
theorem negativeCutoffSymbolL2_fixed (he : ∀ x ∈ tsupport χ, η x = 1)
    (u : NegativeL2Space C g) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (negativeCutoffSymbolL2 g q hm hq hχ u) =
      negativeCutoffSymbolL2 g q hm hq hχ u := by
  apply isClosed_property (denseRange_negativeSmoothEmbedding C g)
    (isClosed_eq ((multiplierL2 I (riemannianVolumeMeasure I M g) hη).continuous.comp
      (negativeCutoffSymbolL2 g q hm hq hχ).continuous)
      (negativeCutoffSymbolL2 g q hm hq hχ).continuous)
  intro s
  simp only [Function.comp_apply, negativeCutoffSymbolL2_smooth]
  change multiplierL2 I (riemannianVolumeMeasure I M g) hη
    (smoothEmbedding I (riemannianVolumeMeasure I M g) _) = _
  rw [multiplierL2_smooth, negativeCutoffSymbolSmooth_fixed g q hm hq hχ hη he]
  rfl

/-- Both entries of the positive localized pair are fixed by the larger
cutoff, even before imposing any weak graph equation. -/
theorem positiveLocalizedPair_fixed (he : ∀ x ∈ tsupport χ, η x = 1)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ u ∧
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (multiplierL2 I (riemannianVolumeMeasure I M g) hχ v +
        positiveCutoffSymbolL2 g q hm hq hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ v +
        positiveCutoffSymbolL2 g q hm hq hχ u := by
  constructor
  · exact multiplierL2_fixed I _ hχ hη he u
  · rw [map_add, multiplierL2_fixed I _ hχ hη he v,
      positiveCutoffSymbolL2_fixed g q hm hq hχ hη he u]

/-- Both entries of the negative localized pair are fixed on the same
original spaces, without an equation or regularity premise. -/
theorem negativeLocalizedPair_fixed (he : ∀ x ∈ tsupport χ, η x = 1)
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ u ∧
    multiplierL2 I (riemannianVolumeMeasure I M g) hη
      (multiplierL2 I (riemannianVolumeMeasure I M g) hχ v +
        negativeCutoffSymbolL2 g q hm hq hχ u) =
      multiplierL2 I (riemannianVolumeMeasure I M g) hχ v +
        negativeCutoffSymbolL2 g q hm hq hχ u := by
  constructor
  · exact multiplierL2_fixed I _ hχ hη he u
  · rw [map_add, multiplierL2_fixed I _ hχ hη he v,
      negativeCutoffSymbolL2_fixed g q hm hq hχ hη he u]
end Chiral
end IndexTheory.Index.Spin4.CutoffSupport4
