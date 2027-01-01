module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-! Bochner integration in coordinates for the established Riemannian volume measure. -/
public section
noncomputable section
open Bundle MeasureTheory Set
open scoped ENNReal Manifold
namespace TauCeti
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

attribute [local instance] extChartAtMeasurableSpaceE extChartAtBorelSpaceE

private theorem exists_chart_density_extension (α : M) :
    ∃ d : E → ℝ≥0∞, Measurable d ∧
      EqOn d (fun y => ENNReal.ofReal
        (chartVolumeDensity (I := I) α ((extChartAt I α).symm y)))
        (extChartAt I α).target ∧ ∀ y, d y < ∞ := by
  have htarget : MeasurableSet (extChartAt I α).target := by
    simpa only [Set.range_domRestrict, PartialEquiv.image_source_eq_target] using
      (measurableEmbedding_extChartAt_restrict (I := I) α).measurableSet_range
  have : IsManifold I (0 + 1) M := by
    simpa using (inferInstance : IsManifold I 1 M)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M => TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hc : ContinuousOn
      (fun y => chartVolumeDensity (I := I) α ((extChartAt I α).symm y))
      (extChartAt I α).target := by
    apply (contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn.comp
      (continuousOn_extChartAt_symm α)
    intro y hy
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source,
      PartialEquiv.symm_target] using (extChartAt I α).symm.map_source hy
  classical
  let d := (extChartAt I α).target.piecewise
    (fun y => ENNReal.ofReal (chartVolumeDensity (I := I) α ((extChartAt I α).symm y))) 0
  refine ⟨d, (ENNReal.continuous_ofReal.comp_continuousOn hc).measurable_piecewise
    continuousOn_const htarget, ?_, ?_⟩
  · intro y hy
    exact Set.piecewise_eq_of_mem _ _ _ hy
  · intro y
    by_cases hy : y ∈ (extChartAt I α).target
    · simp only [d, Set.piecewise_eq_of_mem _ _ _ hy]
      exact ENNReal.ofReal_lt_top
    · simp only [d, Set.piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply, ENNReal.zero_lt_top]

private theorem chart_volume_eq_map_comap (α : M) (d : E → ℝ≥0∞)
    (hd : EqOn d (fun y => ENNReal.ofReal
      (chartVolumeDensity (I := I) α ((extChartAt I α).symm y)))
        (extChartAt I α).target) :
    chartRiemannianVolume (I := I) α =
      (((Module.finBasis ℝ E).addHaar.withDensity d).comap
        ((extChartAt I α).source.domRestrict (extChartAt I α))).map Subtype.val := by
  ext s hs
  rw [chartRiemannianVolume_apply α hs, Measure.map_apply measurable_subtype_coe hs,
    (measurableEmbedding_extChartAt_restrict (I := I) α).comap_apply]
  have hset : (extChartAt I α).source.domRestrict (extChartAt I α) '' Subtype.val ⁻¹' s =
      (extChartAt I α) '' (s ∩ (extChartAt I α).source) := Set.image_domRestrict _ _ _
  have hA : MeasurableSet ((extChartAt I α) '' (s ∩ (extChartAt I α).source)) := by
    rw [← hset]
    exact (measurableEmbedding_extChartAt_restrict (I := I) α).measurableSet_image.mpr
      (hs.preimage measurable_subtype_coe)
  rw [hset, withDensity_apply _ hA]
  apply setLIntegral_congr_fun hA
  intro y hy
  exact (hd ((extChartAt I α).image_source_eq_target.subset
    (Set.image_mono inter_subset_right hy))).symm

/-- Bochner integration against the original chart volume is integration in its
actual coordinates, weighted by the original metric density. No regularity or
integrability assumption on the integrand is imposed. -/
theorem setIntegral_chartRiemannianVolume {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : M) {s : Set M} (hs : MeasurableSet s) (φ : M → F) :
    ∫ x in s, φ x ∂chartRiemannianVolume (I := I) α =
      ∫ y in (extChartAt I α) '' (s ∩ (extChartAt I α).source),
        chartVolumeDensity (I := I) α ((extChartAt I α).symm y) •
          φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
  obtain ⟨d, hd, heq, hfinite⟩ := exists_chart_density_extension (I := I) α
  let e := extChartAt I α
  have hR : MeasurableEmbedding (e.source.domRestrict e) :=
    measurableEmbedding_extChartAt_restrict α
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtype_coe (isOpen_extChartAt_source α).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    Set.image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtype_coe)
  have htarget : e '' (s ∩ e.source) ⊆ e.target :=
    e.image_source_eq_target.subset.trans' (Set.image_mono inter_subset_right)
  have hφ (μ : Measure e.source) : ∫ z, φ z ∂μ =
      ∫ z, (fun y => φ (e.symm y)) (e.source.domRestrict e z) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => by
      simp only [Set.domRestrict_apply, e.left_inv z.2])
  rw [chart_volume_eq_map_comap α d heq, hval.restrict_map, hval.integral_map,
    hR.restrict_comap, himage, hφ]
  refine (hR.integral_map (fun y => φ (e.symm y))).symm.trans ?_
  rw [hR.map_comap, Measure.restrict_restrict hR.measurableSet_range,
    Set.inter_eq_right.2 (himage ▸ Set.image_subset_range _ _),
    setIntegral_withDensity_eq_setIntegral_toReal_smul hd
      (Filter.Eventually.of_forall hfinite) _ hA]
  apply setIntegral_congr_fun hA
  intro y hy
  change (d y).toReal • φ (e.symm y) = _
  rw [heq (htarget hy), ENNReal.toReal_ofReal (chartVolumeDensity_nonneg _ _)]

/-- Over a measurable subset of a chart, the established global Riemannian volume
has the actual Bochner coordinate formula, including boundary and corner models. -/
theorem setIntegral_riemannianVolume_of_subset [LindelofSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : M} {s : Set M} (hs : s ⊆ (chartAt H α).source) (hs' : MeasurableSet s)
    (φ : M → F) :
    ∫ x in s, φ x ∂riemannianVolume I M =
      ∫ y in (extChartAt I α) '' s,
        chartVolumeDensity (I := I) α ((extChartAt I α).symm y) •
          φ ((extChartAt I α).symm y) ∂(Module.finBasis ℝ E).addHaar := by
  rw [← Measure.restrict_restrict_of_subset hs, riemannianVolume_restrict_source,
    setIntegral_chartRiemannianVolume α hs', inter_eq_left.2 (by rwa [extChartAt_source])]

/-- Integrability against the original chart volume is exactly integrability of
the metric-weighted coordinate function; measurability is part of both sides. -/
theorem integrableOn_chartRiemannianVolume_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (α : M) {s : Set M} (hs : MeasurableSet s) (φ : M → F) :
    IntegrableOn φ s (chartRiemannianVolume (I := I) α) ↔
      IntegrableOn (fun y => chartVolumeDensity (I := I) α ((extChartAt I α).symm y) •
        φ ((extChartAt I α).symm y))
        ((extChartAt I α) '' (s ∩ (extChartAt I α).source)) (Module.finBasis ℝ E).addHaar := by
  obtain ⟨d, hd, heq, hfinite⟩ := exists_chart_density_extension (I := I) α
  let e := extChartAt I α
  have hR : MeasurableEmbedding (e.source.domRestrict e) :=
    measurableEmbedding_extChartAt_restrict α
  have hval : MeasurableEmbedding (Subtype.val : e.source → M) :=
    MeasurableEmbedding.subtype_coe (isOpen_extChartAt_source α).measurableSet
  have himage : e.source.domRestrict e '' (Subtype.val ⁻¹' s) = e '' (s ∩ e.source) :=
    Set.image_domRestrict _ _ _
  have hA : MeasurableSet (e '' (s ∩ e.source)) := by
    rw [← himage]
    exact hR.measurableSet_image.mpr (hs.preimage measurable_subtype_coe)
  have htarget : e '' (s ∩ e.source) ⊆ e.target :=
    e.image_source_eq_target.subset.trans' (Set.image_mono inter_subset_right)
  have hφ : φ ∘ (Subtype.val : e.source → M) =
      (fun y => φ (e.symm y)) ∘ e.source.domRestrict e := by
    funext z
    simp only [Function.comp_apply, Set.domRestrict_apply, e.left_inv z.2]
  rw [IntegrableOn, chart_volume_eq_map_comap α d heq, hval.restrict_map,
    hval.integrable_map_iff, hR.restrict_comap, himage, hφ,
    ← hR.integrable_map_iff, hR.map_comap,
    Measure.restrict_restrict hR.measurableSet_range,
    Set.inter_eq_right.2 (himage ▸ Set.image_subset_range _ _),
    restrict_withDensity hA,
    integrable_withDensity_iff_integrable_smul' hd (Filter.Eventually.of_forall hfinite)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem hA] with y hy
  rw [heq (htarget hy), ENNReal.toReal_ofReal (chartVolumeDensity_nonneg _ _)]

/-- Integrability on a measurable subset of a chart for the original global
Riemannian volume is exactly metric-weighted coordinate integrability. -/
theorem integrableOn_riemannianVolume_iff_of_subset [LindelofSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : M} {s : Set M} (hs : s ⊆ (chartAt H α).source) (hs' : MeasurableSet s)
    (φ : M → F) :
    IntegrableOn φ s (riemannianVolume I M) ↔
      IntegrableOn (fun y => chartVolumeDensity (I := I) α ((extChartAt I α).symm y) •
        φ ((extChartAt I α).symm y)) ((extChartAt I α) '' s) (Module.finBasis ℝ E).addHaar := by
  change Integrable φ ((riemannianVolume I M).restrict s) ↔ _
  rw [← Measure.restrict_restrict_of_subset hs, riemannianVolume_restrict_source]
  exact (integrableOn_chartRiemannianVolume_iff α hs' φ).trans (by
    rw [inter_eq_left.2 (by rwa [extChartAt_source])])

end TauCeti
