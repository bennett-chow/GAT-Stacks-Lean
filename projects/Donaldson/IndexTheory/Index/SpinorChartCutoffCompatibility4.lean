import IndexTheory.Index.HermitianSectionChartAE
import IndexTheory.Index.SpinorCutoffSupport4
import IndexTheory.Index.HermitianSectionNestedCutoff
import IndexTheory.Index.SpinorChartCoefficients4

noncomputable section
namespace IndexTheory.Index.ChartCutoffCompatibility
open Bundle Filter Function MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2 HermitianSectionChartAE
open HermitianScalarMultiplier
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [SecondCountableTopology F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [I.Boundaryless] [SecondCountableTopology F] [CompleteSpace F]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V] in
/-- Literal original smooth cutoff composition in the same chart coordinates. -/
theorem chartCoordinates_smoothMultiplier (g : SmoothRiemannianMetric I M)
    (a b : M) {γ ζ : M → ℝ} (hγ : ContMDiff I 𝓘(ℝ,ℝ) ∞ γ)
    (hone : ∀ x ∈ tsupport γ, ζ x = 1)
    (s : SmoothL2 (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    chartCoordinatesLinear I a b ζ (toSection I (riemannianVolumeMeasure I M g)
      (smoothMultiplier I (riemannianVolumeMeasure I M g) hγ s)) =
      chartCoordinatesLinear I a b γ (toSection I (riemannianVolumeMeasure I M g) s) := by
  change pushed I a (cutoffCoordinates I b ζ _) = pushed I a (cutoffCoordinates I b γ _)
  congr 1
  funext x
  change ζ x • (trivializationAt F V b).linearMapAt ℂ x
    (γ x • toSection I (riemannianVolumeMeasure I M g) s x) =
    γ x • (trivializationAt F V b).linearMapAt ℂ x
      (toSection I (riemannianVolumeMeasure I M g) s x)
  rw [LinearMap.map_smul_of_tower]
  by_cases hx : x ∈ tsupport γ
  · rw [hone x hx,one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul,smul_zero]

/-- The two actual bounded chart maps agree on the original dense smooth
carrier, hence on the SAME completed section space. -/
theorem chartL2_multiplier (g : SmoothRiemannianMetric I M)
    (a b : M) {γ ζ : M → ℝ} (hγ : ContMDiff I 𝓘(ℝ,ℝ) ∞ γ)
    (hζ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ)
    (hγa : tsupport γ ⊆ (chartAt H a).source)
    (hγb : tsupport γ ⊆ (trivializationAt F V b).baseSet)
    (hζa : tsupport ζ ⊆ (chartAt H a).source)
    (hζb : tsupport ζ ⊆ (trivializationAt F V b).baseSet)
    (hone : ∀ x ∈ tsupport γ, ζ x = 1)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    chartL2 I g a b hζ hζa hζb
      (multiplierL2 I (riemannianVolumeMeasure I M g) hγ u) =
      chartL2 I g a b hγ hγa hγb u := by
  let μ := riemannianVolumeMeasure I M g
  apply isClosed_property (denseRange_smoothEmbedding I μ)
    (isClosed_eq ((chartL2 I g a b hζ hζa hζb).continuous.comp
      (multiplierL2 I μ hγ).continuous) (chartL2 I g a b hγ hγa hγb).continuous)
  intro s
  simp only [Function.comp_apply]
  rw [multiplierL2_smooth, chartL2_smoothEmbedding, chartL2_smoothEmbedding]
  apply Lp.ext
  have hleft := (chartCoordinates_memLp I a b hζ hζa hζb
    (toSection I μ (smoothMultiplier I μ hγ s))).coeFn_toLp
  have hright := (chartCoordinates_memLp I a b hγ hγa hγb (toSection I μ s)).coeFn_toLp
  filter_upwards [hleft,hright] with y hy hz
  change ((chartCoordinates_memLp I a b hζ hζa hζb
    (toSection I μ (smoothMultiplier I μ hγ s))).toLp _) y =
    ((chartCoordinates_memLp I a b hγ hγa hγb (toSection I μ s)).toLp _) y
  rw [hy,hz,chartCoordinates_smoothMultiplier I g a b hγ hone s]

/-- Being fixed by the inner original multiplier identifies the outer chart
class with the actual smaller-cutoff chart class. -/
theorem chartL2_eq_inner_of_fixed (g : SmoothRiemannianMetric I M)
    (a b : M) {γ ζ : M → ℝ} (hγ : ContMDiff I 𝓘(ℝ,ℝ) ∞ γ)
    (hζ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ)
    (hγa : tsupport γ ⊆ (chartAt H a).source)
    (hγb : tsupport γ ⊆ (trivializationAt F V b).baseSet)
    (hζa : tsupport ζ ⊆ (chartAt H a).source)
    (hζb : tsupport ζ ⊆ (trivializationAt F V b).baseSet)
    (hone : ∀ x ∈ tsupport γ, ζ x = 1)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) hγ u = u) :
    chartL2 I g a b hζ hζa hζb u = chartL2 I g a b hγ hγa hγb u := by
  have h := chartL2_multiplier I g a b hγ hζ hγa hγb hζa hζb hone u
  rwa [hu] at h

/-- Genuine compact AE support of the chosen outer-chart representative follows
from the fixed-cutoff identity; it is not asserted pointwise. -/
theorem chartL2_ae_zero_off_inner_of_fixed (g : SmoothRiemannianMetric I M)
    (a b : M) {γ ζ : M → ℝ} (hγ : ContMDiff I 𝓘(ℝ,ℝ) ∞ γ)
    (hζ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ)
    (hγa : tsupport γ ⊆ (chartAt H a).source)
    (hγb : tsupport γ ⊆ (trivializationAt F V b).baseSet)
    (hζa : tsupport ζ ⊆ (chartAt H a).source)
    (hζb : tsupport ζ ⊆ (trivializationAt F V b).baseSet)
    (hone : ∀ x ∈ tsupport γ, ζ x = 1)
    (u : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
    (hu : multiplierL2 I (riemannianVolumeMeasure I M g) hγ u = u) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∉ (fun x => toEuclidean (extChartAt I a x)) '' tsupport γ →
        chartL2 I g a b hζ hζa hζb u y = 0 := by
  rw [chartL2_eq_inner_of_fixed I g a b hγ hζ hγa hγb hζa hζb hone u hu]
  exact chartL2_ae_zero_off_cutoff_image I g a b hγ hγa hγb u

end IndexTheory.Index.ChartCutoffCompatibility

namespace IndexTheory.Index.ChartCutoffCompatibility
open Bundle Filter Set
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [IsManifold I ∞ M] [T2Space M] in
/-- A neighborhood on which the outer cutoff is one gives an actual open
Euclidean test region containing the entire compact inner chart support. -/
theorem exists_chart_test_region (a : M) {K U : Set M} {ζ : M → ℝ}
    (hK : IsCompact K) (hKa : K ⊆ (chartAt H a).source)
    (hU : IsOpen U) (hKU : K ⊆ U) (hone : ∀ᶠ x in 𝓝ˢ K, ζ x = 1) :
    IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' K) ∧
      ∃ Ω : Set EuStd, IsOpen Ω ∧
        (fun x => toEuclidean (extChartAt I a x)) '' K ⊆ Ω ∧
        Ω ⊆ toEuclidean '' ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' U) ∧
        ∀ y ∈ Ω, ζ ((extChartAt I a).symm (toEuclidean.symm y)) = 1 := by
  have hc := (image_extChartAt_compact_subset_target_of_subset (I := I) hK hKa).1
  refine ⟨?_, ?_⟩
  · simpa only [Set.image_image] using hc.image toEuclidean.continuous
  obtain ⟨N,hN,hKN,hNe⟩ := mem_nhdsSet_iff_exists.mp hone
  let Ω : Set EuStd := toEuclidean ''
    ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' (U ∩ N))
  refine ⟨Ω,?_,?_,?_,?_⟩
  · exact toEuclidean.isOpenMap _ ((continuousOn_extChartAt_symm a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) (hU.inter hN))
  · rintro _ ⟨x,hx,rfl⟩
    have hs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hKa hx
    refine ⟨extChartAt I a x,⟨(extChartAt I a).map_source hs,?_⟩,rfl⟩
    simpa only [mem_preimage,mem_inter_iff,(extChartAt I a).left_inv hs] using And.intro (hKU hx) (hKN hx)
  · rintro _ ⟨z,⟨hz,hzU,hzN⟩,rfl⟩
    exact ⟨z,⟨hz,hzU⟩,rfl⟩
  · rintro _ ⟨z,⟨hz,hzU,hzN⟩,rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply,mem_ofPred_eq] using hNe hzN

end IndexTheory.Index.ChartCutoffCompatibility

namespace IndexTheory.Index.Spin4.ChartCutoffCompatibility4
open Bundle Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianScalarMultiplier
open WeakLocalization4 CutoffSupport4 ChartCutoffCompatibility ChartCoefficients4
open scoped Manifold ContDiff Topology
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
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- BOTH actual localized positive graph entries have the same compact AE
chart support, including the non-pointwise original Clifford correction. -/
theorem positiveLocalizedPair_chart_ae_zero
    (a b : M) {χ γ ζ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (hγ : ContMDiff I 𝓘(ℝ,ℝ) ∞ γ)
    (hζ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ)
    (hγa : tsupport γ ⊆ (chartAt H a).source) (hγb : tsupport γ ⊆ C.baseSet (C.indexAt b))
    (hζa : tsupport ζ ⊆ (chartAt H a).source) (hζb : tsupport ζ ⊆ C.baseSet (C.indexAt b))
    (hγχ : ∀ x ∈ tsupport χ, γ x = 1) (hζγ : ∀ x ∈ tsupport γ, ζ x = 1)
    (u : PositiveL2Space C g) (f : NegativeL2Space C g) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∉ (fun x => toEuclidean (extChartAt I a x)) '' tsupport γ →
        chartL2 I g a b hζ hζa hζb
          (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) y = 0 ∧
        chartL2 I g a b hζ hζa hζb
          (multiplierL2 I (riemannianVolumeMeasure I M g) hχ f +
            positiveCutoffSymbolL2 g q hm hq hχ u) y = 0 := by
  obtain ⟨hu,hf⟩ := positiveLocalizedPair_fixed g q hm hq hχ hγ hγχ u f
  have hau := chartL2_ae_zero_off_inner_of_fixed I g a b hγ hζ hγa hγb hζa hζb hζγ _ hu
  have haf := chartL2_ae_zero_off_inner_of_fixed I g a b hγ hζ hγa hγb hζa hζb hζγ _ hf
  filter_upwards [hau,haf] with y hy hz using fun hn => ⟨hy hn,hz hn⟩

set_option backward.isDefEq.respectTransparency false in
/-- The opposite localized pair has the identical actual compact AE support. -/
theorem negativeLocalizedPair_chart_ae_zero
    (a b : M) {χ γ ζ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ) (hγ : ContMDiff I 𝓘(ℝ,ℝ) ∞ γ)
    (hζ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ)
    (hγa : tsupport γ ⊆ (chartAt H a).source) (hγb : tsupport γ ⊆ C.baseSet (C.indexAt b))
    (hζa : tsupport ζ ⊆ (chartAt H a).source) (hζb : tsupport ζ ⊆ C.baseSet (C.indexAt b))
    (hγχ : ∀ x ∈ tsupport χ, γ x = 1) (hζγ : ∀ x ∈ tsupport γ, ζ x = 1)
    (u : NegativeL2Space C g) (f : PositiveL2Space C g) :
    ∀ᵐ y ∂(volume : Measure EuStd),
      y ∉ (fun x => toEuclidean (extChartAt I a x)) '' tsupport γ →
        chartL2 I g a b hζ hζa hζb
          (multiplierL2 I (riemannianVolumeMeasure I M g) hχ u) y = 0 ∧
        chartL2 I g a b hζ hζa hζb
          (multiplierL2 I (riemannianVolumeMeasure I M g) hχ f +
            negativeCutoffSymbolL2 g q hm hq hχ u) y = 0 := by
  obtain ⟨hu,hf⟩ := negativeLocalizedPair_fixed g q hm hq hχ hγ hγχ u f
  have hau := chartL2_ae_zero_off_inner_of_fixed I g a b hγ hζ hγa hγb hζa hζb hζγ _ hu
  have haf := chartL2_ae_zero_off_inner_of_fixed I g a b hγ hζ hγa hγb hζa hζb hζγ _ hf
  filter_upwards [hau,haf] with y hy hz using fun hn => ⟨hy hn,hz hn⟩

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
set_option backward.isDefEq.respectTransparency false in
/-- Construct an outer smooth chart cutoff and an actual OPEN test region
around the whole compact inner chart support, in the precise coefficient domain. -/
theorem exists_outer_cutoff_chart_region (a b : M) (γ : M → ℝ)
    (hγa : tsupport γ ⊆ (chartAt H a).source)
    (hγb : tsupport γ ⊆ C.baseSet (C.indexAt b)) :
    ∃ (ζ : M → ℝ), ContMDiff I 𝓘(ℝ,ℝ) ∞ ζ ∧
      tsupport ζ ⊆ (chartAt H a).source ∧ tsupport ζ ⊆ C.baseSet (C.indexAt b) ∧
      (∀ x ∈ tsupport γ, ζ x = 1) ∧
      IsCompact ((fun x => toEuclidean (extChartAt I a x)) '' tsupport γ) ∧
      ∃ Ω : Set EuStd, IsOpen Ω ∧
        (fun x => toEuclidean (extChartAt I a x)) '' tsupport γ ⊆ Ω ∧
        Ω ⊆ chartCoefficientDomain (C := C) a b ∧
        ∀ y ∈ Ω, ζ (chartInverse (I := I) a y) = 1 := by
  obtain ⟨ζ,hζ,hζa,hζb,he,_⟩ := NestedChartCutoff.exists_nested_chart_cutoff
    (F := positiveSpinors) (V := C.positiveCore.Fiber) I a b γ hγa hγb
  obtain ⟨hc,Ω,hΩ,hKΩ,hΩd,hΩe⟩ := exists_chart_test_region I a
    (isClosed_tsupport γ).isCompact hγa (C.isOpen_baseSet (C.indexAt b)) hγb he
  exact ⟨ζ,hζ,hζa,hζb,he.self_of_nhdsSet,hc,Ω,hΩ,hKΩ,hΩd,hΩe⟩

end IndexTheory.Index.Spin4.ChartCutoffCompatibility4
