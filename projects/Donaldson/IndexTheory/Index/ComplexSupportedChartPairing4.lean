import IndexTheory.Index.HermitianSupportedL2Pairing
import IndexTheory.Index.SpinorSupportedVariationPairing4
import IndexTheory.Index.SpinorChartWeightedDistribution4
import IndexTheory.Index.HermitianSectionNestedCutoff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.HermitianComplexChartPairing
section CompletedPairing
open MeasureTheory Set Filter Topology Bundle Manifold Function
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual complex Bochner integration against the local Riemannian measure
is the weighted integral on the original extended-chart target. -/
theorem integral_chartLocalMeasure_complex_ae
    (g : SmoothRiemannianMetric I M) (x₀ : M)
    (h : M → ℂ)
    (hh_meas : AEStronglyMeasurable h (chartLocalMeasure (I := I) g x₀)) :
    ∫ x, h x ∂(chartLocalMeasure (I := I) g x₀)
      = ∫ y in (extChartAt I x₀).target,
          (chartDensity g x₀ ((extChartAt I x₀).symm y) : ℂ) *
            h ((extChartAt I x₀).symm y)
          ∂(modelHaar (E := E)) := by
  have htarget_meas : MeasurableSet (extChartAt I x₀).target :=
    measurableSet_extChartAt_target (I := I) x₀
  set μ₀ : MeasureTheory.Measure E :=
    (modelHaar (E := E)).restrict (extChartAt I x₀).target with hμ₀
  set w : E → ℝ≥0∞ :=
    fun y => ENNReal.ofReal
      (chartDensity g x₀ ((extChartAt I x₀).symm y)) with hw
  set μ₁ : MeasureTheory.Measure E := μ₀.withDensity w with hμ₁
  have h_unfold :
      chartLocalMeasure (I := I) g x₀ =
        MeasureTheory.Measure.map (extChartAt I x₀).symm μ₁ := rfl
  have hh_map : AEStronglyMeasurable h
      (MeasureTheory.Measure.map (extChartAt I x₀).symm μ₁) := by
    rw [← h_unfold]
    exact hh_meas
  rw [h_unfold]
  have haem_symm : AEMeasurable ((extChartAt I x₀).symm) μ₁ := by
    have haem_base : AEMeasurable ((extChartAt I x₀).symm) μ₀ :=
      aemeasurable_extChartAt_symm_restrict_target (I := I) (E := E) x₀
    have hac : μ₁ ≪ μ₀ := by
      simpa [hμ₁] using MeasureTheory.withDensity_absolutelyContinuous (μ := μ₀) w
    exact haem_base.mono_ac hac
  have h_integral_map :
      ∫ x, h x ∂(MeasureTheory.Measure.map (extChartAt I x₀).symm μ₁)
        = ∫ y, h ((extChartAt I x₀).symm y) ∂μ₁ := by
    exact MeasureTheory.integral_map haem_symm hh_map
  rw [h_integral_map]
  have hwd_aem : AEMeasurable w μ₀ :=
    aemeasurable_chartDensity_symm_pullback (I := I) g x₀
  have hw_lt_top : ∀ᵐ y ∂μ₀, w y < (⊤ : ℝ≥0∞) := by
    refine Filter.Eventually.of_forall (fun y => ?_)
    simp [hw]
  have h_withDensity :
      ∫ y, h ((extChartAt I x₀).symm y) ∂μ₁
        = ∫ y, (w y).toReal • h ((extChartAt I x₀).symm y) ∂μ₀ := by
    simpa [hμ₁] using
      integral_withDensity_eq_integral_toReal_smul₀ (μ := μ₀)
        (f := w) hwd_aem hw_lt_top
        (g := fun y : E => h ((extChartAt I x₀).symm y))
  rw [h_withDensity]
  have hw_toReal : ∀ y ∈ (extChartAt I x₀).target,
      (w y).toReal = chartDensity g x₀ ((extChartAt I x₀).symm y) := by
    intro y hy
    have hsource : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
      have := (extChartAt I x₀).map_target hy
      rw [extChartAt_source_eq_chartAt_source (I := I)] at this
      exact this
    have hbase : (extChartAt I x₀).symm y ∈
        (trivializationAt E (TangentSpace I) x₀).baseSet := hsource
    have hpos : 0 < chartDensity g x₀ ((extChartAt I x₀).symm y) :=
      chartDensity_pos (I := I) g x₀ hbase
    change (ENNReal.ofReal (chartDensity g x₀ ((extChartAt I x₀).symm y))).toReal
        = chartDensity g x₀ ((extChartAt I x₀).symm y)
    exact ENNReal.toReal_ofReal hpos.le
  have h_restrict :
      ∫ y, (w y).toReal • h ((extChartAt I x₀).symm y) ∂μ₀
        = ∫ y in (extChartAt I x₀).target,
            (w y).toReal • h ((extChartAt I x₀).symm y)
          ∂(modelHaar (E := E)) := by
    simp [hμ₀]
  rw [h_restrict]
  refine setIntegral_congr_fun htarget_meas (fun y hy => ?_)
  rw [hw_toReal y hy, RCLike.real_smul_eq_coe_mul]
  rfl


/-- A supported measurable complex function has the genuine density-weighted
chart integral for the original Riemannian volume. Generic Bochner map and
density identities apply even without a separate integrability premise. -/
theorem integral_eq_integral_chartDensity_complex_of_support_in_chart
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℂ}
    (hf : Measurable f)
    (hsupp : ∀ x, x ∉ (chartAt H a).source → f x = 0) :
    ∫ x, f x ∂(riemannianVolumeMeasure I M g) =
      ∫ y in (extChartAt I a).target,
        (chartDensity g a ((extChartAt I a).symm y) : ℂ) * f ((extChartAt I a).symm y)
        ∂(modelHaar (E := E)) := by
  calc
    _ = ∫ x in (chartAt H a).source, f x ∂(riemannianVolumeMeasure I M g) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    _ = ∫ x in (chartAt H a).source, f x ∂(chartLocalMeasure (I := I) g a) := by
      rw [volume_restrict_eq (I := I) g a]
    _ = ∫ x, f x ∂(chartLocalMeasure (I := I) g a) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hsupp
    _ = _ := integral_chartLocalMeasure_complex_ae g a f hf.aestronglyMeasurable

/-- The explicit density-weighted chart function transported to the SAME pinned
Euclidean coordinates, with literal zero extension outside the chart target. -/
def chartDensityPush (g : SmoothRiemannianMetric I M) (a : M) (f : M → ℂ)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℂ :=
  ((extChartAt I a).target.indicator (fun z =>
    (chartDensity g a ((extChartAt I a).symm z) : ℂ) * f ((extChartAt I a).symm z)))
      ((toEuclidean (E := E)).symm y)

/-- Whole complex integral transport retains the actual density and target
indicator; the model Haar-to-Euclidean volume normalization is explicit. -/
theorem integral_eq_integral_Euclidean_of_support_in_chart
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℂ}
    (hf : Measurable f)
    (hsupp : ∀ x, x ∉ (chartAt H a).source → f x = 0) :
    ∫ x, f x ∂(riemannianVolumeMeasure I M g) =
      ∫ y, chartDensityPush g a f y := by
  rw [integral_eq_integral_chartDensity_complex_of_support_in_chart g a hf hsupp]
  rw [← integral_indicator (measurableSet_extChartAt_target (I := I) a)]
  have he := ChartWeightedDistribution.integral_comp_toEuclidean (E := E)
    (chartDensityPush g a f)
  simpa only [chartDensityPush, ContinuousLinearEquiv.symm_apply_apply] using he

/-- Actual L1 transport to Euclidean volume, not merely equality of total
Bochner integrals. No support assertion is imposed on a chosen Lp representative. -/
theorem integrable_chartDensityPush_of_support_in_chart
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℂ}
    (hf : Measurable f) (hi : Integrable f (riemannianVolumeMeasure I M g))
    (hsupp : ∀ x, x ∉ (chartAt H a).source → f x = 0) :
    Integrable (chartDensityPush g a f) volume := by
  have hs : Function.support f ⊆ (chartAt H a).source := by
    intro x hx
    by_contra hn
    exact hx (hsupp x hn)
  have hlocal : Integrable f (chartLocalMeasure (I := I) g a) := by
    apply (integrableOn_iff_integrable_of_support_subset hs).mp
    change Integrable f ((chartLocalMeasure (I := I) g a).restrict (chartAt H a).source)
    rw [← volume_restrict_eq (I := I) g a]
    exact hi.integrableOn
  let μ₀ := (modelHaar (E := E)).restrict (extChartAt I a).target
  let w : E → ℝ≥0∞ := fun y => ENNReal.ofReal
    (chartDensity g a ((extChartAt I a).symm y))
  have hsymm : AEMeasurable (extChartAt I a).symm (μ₀.withDensity w) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := I) (E := E) a).mono_ac
      (withDensity_absolutelyContinuous μ₀ w)
  have hpull : Integrable (fun y => f ((extChartAt I a).symm y)) (μ₀.withDensity w) :=
    (integrable_map_measure hf.aestronglyMeasurable hsymm).mp hlocal
  have hw : AEMeasurable w μ₀ := aemeasurable_chartDensity_symm_pullback (I := I) g a
  have hfinite : ∀ᵐ y ∂μ₀, w y < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hweight := (integrable_withDensity_iff_integrable_smul₀' hw hfinite).mp hpull
  have htarget := measurableSet_extChartAt_target (I := I) a
  have hcomplex : Integrable (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * f ((extChartAt I a).symm y)) μ₀ := by
    apply hweight.congr
    filter_upwards [ae_restrict_mem htarget] with y hy
    have hsource : (extChartAt I a).symm y ∈ (chartAt H a).source := by
      simpa only [extChartAt_source] using (extChartAt I a).map_target hy
    have hpos := chartDensity_pos (I := I) g a hsource
    dsimp only [w]
    rw [ENNReal.toReal_ofReal hpos.le, RCLike.real_smul_eq_coe_mul]
    rfl
  have hind : Integrable ((extChartAt I a).target.indicator (fun y =>
      (chartDensity g a ((extChartAt I a).symm y) : ℂ) * f ((extChartAt I a).symm y)))
        (modelHaar (E := E)) := (integrable_indicator_iff htarget).mpr hcomplex
  apply (ChartWeightedDistribution.integrable_comp_toEuclidean_iff (E := E)
    (chartDensityPush g a f)).mp
  simpa only [chartDensityPush, ContinuousLinearEquiv.symm_apply_apply] using hind

open HermitianSectionL2 HermitianSectionLocalL2 HermitianScalarMultiplier
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [SecondCountableTopology F] [CompleteSpace F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V] [UnitaryAtlas F V]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance volumeFinite (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive (g : SmoothRiemannianMetric I M) :
    (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

/-- Actual integrability of the literal cutoff integrand, derived from L2
Holder and the genuine multiplier AE law, with arbitrary completed inputs. -/
theorem integrable_cutoff_pairing
    (g : SmoothRiemannianMetric I M) (b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (u v : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => inner ℂ (η x • localL2 I (riemannianVolumeMeasure I M g) b u x)
      (localL2 I (riemannianVolumeMeasure I M g) b v x)) (riemannianVolumeMeasure I M g) := by
  apply (L2.integrable_inner (𝕜 := ℂ)
    (localL2 I (riemannianVolumeMeasure I M g) b
      (multiplierL2 I (riemannianVolumeMeasure I M g) hη u))
    (localL2 I (riemannianVolumeMeasure I M g) b v)).congr
  filter_upwards [localL2_multiplierL2_ae I (riemannianVolumeMeasure I M g) hη b u] with x hx
  rw [hx]

/-- The explicit Euclidean density integrand is genuinely integrable for
arbitrary original completed inputs and a base-supported smooth cutoff. -/
theorem integrable_cutoff_pairing_Euclidean
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (u v : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    Integrable (chartDensityPush g a (fun x => inner ℂ
      (η x • localL2 I (riemannianVolumeMeasure I M g) b u x)
      (localL2 I (riemannianVolumeMeasure I M g) b v x))) volume := by
  apply integrable_chartDensityPush_of_support_in_chart g a
  · exact (hη.continuous.measurable.smul
      (Lp.stronglyMeasurable (localL2 I (riemannianVolumeMeasure I M g) b u)).measurable).inner
      (Lp.stronglyMeasurable (localL2 I (riemannianVolumeMeasure I M g) b v)).measurable
  · exact integrable_cutoff_pairing g b hη u v
  · intro x hx
    have hz : η x = 0 := by
      by_contra hn
      exact hx (ha (subset_tsupport η hn))
    simp only [hz, zero_smul, inner_zero_left]

/-- Both inputs are arbitrary original L2 sections. Pointwise base support is
proved for eta times the local representative, before any AE rewrite. -/
theorem inner_multiplierL2_eq_chartDensity
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (u v : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inner ℂ (multiplierL2 I (riemannianVolumeMeasure I M g) hη u) v =
      ∫ y in (extChartAt I a).target,
        (chartDensity g a ((extChartAt I a).symm y) : ℂ) *
          inner ℂ (η ((extChartAt I a).symm y) •
            localL2 I (riemannianVolumeMeasure I M g) b u ((extChartAt I a).symm y))
            (localL2 I (riemannianVolumeMeasure I M g) b v ((extChartAt I a).symm y))
          ∂(modelHaar (E := E)) := by
  let μ := riemannianVolumeMeasure I M g
  have hm : Measurable (fun x => inner ℂ (η x • localL2 I μ b u x) (localL2 I μ b v x)) :=
    (hη.continuous.measurable.smul (Lp.stronglyMeasurable (localL2 I μ b u)).measurable).inner
      (Lp.stronglyMeasurable (localL2 I μ b v)).measurable
  calc
    _ = inner ℂ (localL2 I μ b (multiplierL2 I μ hη u)) (localL2 I μ b v) :=
      HermitianSupportedL2Pairing.inner_multiplierL2_localL2 I μ b hη hb u v
    _ = ∫ x, inner ℂ (η x • localL2 I μ b u x) (localL2 I μ b v x) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [localL2_multiplierL2_ae I μ hη b u] with x hx
      rw [hx]
    _ = _ := integral_eq_integral_chartDensity_complex_of_support_in_chart g a hm (by
      intro x hx
      have hz : η x = 0 := by
        by_contra hn
        exact hx (ha (subset_tsupport η hn))
      simp only [hz, zero_smul, inner_zero_left])

/-- The actual completed supported pairing in the original EuStd volume. -/
theorem inner_multiplierL2_eq_Euclidean
    (g : SmoothRiemannianMetric I M) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ (trivializationAt F V b).baseSet)
    (u v : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)) :
    inner ℂ (multiplierL2 I (riemannianVolumeMeasure I M g) hη u) v =
      ∫ y, chartDensityPush g a (fun x => inner ℂ
        (η x • localL2 I (riemannianVolumeMeasure I M g) b u x)
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  rw [inner_multiplierL2_eq_chartDensity g a b hη ha hb u v]
  rw [← integral_indicator (measurableSet_extChartAt_target (I := I) a)]
  have he := ChartWeightedDistribution.integral_comp_toEuclidean (E := E)
    (chartDensityPush g a (fun x => inner ℂ
      (η x • localL2 I (riemannianVolumeMeasure I M g) b u x)
      (localL2 I (riemannianVolumeMeasure I M g) b v x)))
  simpa only [chartDensityPush, ContinuousLinearEquiv.symm_apply_apply] using he
end CompletedPairing
end IndexTheory.Index.HermitianComplexChartPairing

namespace IndexTheory.Index.Spin4.SupportedChartPairing4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionLocalL2 HermitianScalarMultiplier
open VariationCompact4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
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

open HermitianComplexChartPairing

/-- Genuine normalized positive variation, arbitrary original L2 spinors,
actual density and the literal outer cutoff in Euclidean volume. -/
theorem inner_positiveVariationL2_eq_Euclidean
    (γ : SmoothRealOneForm (I := I) (M := M)) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x, γ x ≠ 0 → η x = 1)
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    inner ℂ (positiveVariationL2 g q hm hq γ u) v =
      ∫ y, chartDensityPush g a (fun x => inner ℂ
        (η x • localL2 I (riemannianVolumeMeasure I M g) b
          (positiveVariationL2 g q hm hq γ u) x)
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  have h := inner_multiplierL2_eq_Euclidean
    (F := negativeSpinors) (V := C.negativeCore.Fiber) g a b hη ha hb
    (positiveVariationL2 g q hm hq γ u) v
  have heq := SupportedVariationPairing4.multiplier_positiveVariationL2_of_eq_one
    g q hm hq γ hη he u
  exact (congrArg (fun w => inner ℂ w v) heq).symm.trans h

/-- Genuine normalized negative variation, arbitrary original L2 spinors,
actual density and the literal outer cutoff in Euclidean volume. -/
theorem inner_negativeVariationL2_eq_Euclidean
    (γ : SmoothRealOneForm (I := I) (M := M)) (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (ha : tsupport η ⊆ (chartAt H a).source)
    (hb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (he : ∀ x, γ x ≠ 0 → η x = 1)
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    inner ℂ (negativeVariationL2 g q hm hq γ u) v =
      ∫ y, chartDensityPush g a (fun x => inner ℂ
        (η x • localL2 I (riemannianVolumeMeasure I M g) b
          (negativeVariationL2 g q hm hq γ u) x)
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  have h := inner_multiplierL2_eq_Euclidean
    (F := positiveSpinors) (V := C.positiveCore.Fiber) g a b hη ha hb
    (negativeVariationL2 g q hm hq γ u) v
  have heq := SupportedVariationPairing4.multiplier_negativeVariationL2_of_eq_one
    g q hm hq γ hη he u
  exact (congrArg (fun w => inner ℂ w v) heq).symm.trans h

end IndexTheory.Index.Spin4.SupportedChartPairing4
