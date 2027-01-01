/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentMovingVolumeContinuity
import RicciFlow.VolumeDichotomy.TangentGoodSliceCharts
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-! A fixed future-pole kernel has uniformly positive mass in an actual
compact regular-chart core near an admitted interior time. The density and
its joint continuity are obtained from the native regular-chart conjugate
heat law; no reference mass or density positivity premise is imposed. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {h : ℝ} (F : MetricFlow.{u} (Iio h)) (φ : F.RegularChart) :
    BorelSpace φ.Carrier := ⟨rfl⟩

/-- Actual future-kernel masses of one compact chart core stay positive as
the source time approaches an interior chart time. Full support is required
only at that one time, and is supplied by the original metric-flow pair. -/
theorem exists_eventually_reference_kernel_core_mass
    {h : ℝ} (F : MetricFlow.{u} (Iio h)) (T : Iio h) (p : F.Slice T)
    (φ : F.RegularChart) {c b d r : ℝ}
    (hcb : c < b) (hbd : b < d) (hdr : d < r) (hrT : r < (T : ℝ))
    (hchart : Icc c r ⊆ φ.times) (q : φ.Carrier) {K : Set φ.Carrier}
    (hK : IsCompact K) (hKq : K ∈ 𝓝 q)
    (hsupport : (F.kernel ⟨b, φ.times_subset (hchart ⟨hcb.le, (hbd.trans hdr).le⟩)⟩ T
      (hbd.trans (hdr.trans hrT)).le p).support = univ)
    (time : ℕ → Iio h) (htime : Tendsto (fun i => (time i : ℝ)) atTop (𝓝 b))
    (hbefore : ∀ i, time i ≤ T) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop, ∃ hi : (time i : ℝ) ∈ Icc c d,
      β ≤ (F.kernel (time i) T (hbefore i) p).real
        (φ.slice ⟨time i,hchart ⟨hi.1,hi.2.trans hdr.le⟩⟩ '' K) := by
  have hacc (t : Iio h) : IsLeftAccumulationTime (Iio h) t := by
    have ht : (t : ℝ) < h := t.property
    apply isLeftAccumulationTime_of_ordConnected ordConnected_Iio t
    refine ⟨⟨(t : ℝ)-1, ?_⟩, ?_⟩
    · change (t : ℝ)-1 < h
      linarith
    · change (t : ℝ)-1 < t
      linarith
  let J := Iio (T : ℝ)
  have hJI : J ⊆ Iio h := by
    intro s hs
    change s < T at hs
    change s < h
    exact hs.trans T.property
  let μ := F.kernelFlowFrom T p hJI (fun _ hs => hs.le)
  obtain ⟨v,hv0,hvμ,hveq⟩ := φ.exists_conjugateDensity hJI ordConnected_Iio μ
  have hJ (t : ℝ) (ht : t ∈ Icc c d) : t ∈ J := ht.2.trans_lt (hdr.trans hrT)
  have hφ (t : ℝ) (ht : t ∈ Icc c d) : t ∈ φ.times :=
    hchart ⟨ht.1,ht.2.trans hdr.le⟩
  have hlater : ∃ r' ∈ J, r' ∈ φ.times ∧ d < r' :=
    ⟨r,hrT,hchart ⟨hcb.le.trans (hbd.le.trans hdr.le),le_rfl⟩,hdr⟩
  have hcJ : c ∈ J := (hcb.trans (hbd.trans (hdr.trans hrT)))
  have hdJ : d ∈ J := hdr.trans hrT
  have hcφ : c ∈ φ.times := hchart ⟨le_rfl,(hcb.trans (hbd.trans hdr)).le⟩
  have hdφ : d ∈ φ.times := hchart ⟨(hcb.trans hbd).le,hdr.le⟩
  have hclass := hveq c d hcJ hcφ hdJ hdφ hlater (hcb.trans hbd).le
  have hg : LocallySmoothOn φ.metric (Icc c d) :=
    φ.isRicciFlowOn.locallySmooth c hcφ d hdφ (hcb.trans hbd).le
  have hc := tangent_continuousOn_setIntegral_moving_volume_compact hg isCompact_Icc
    (φ.metric b) hK (hclass.jointCont.mono (prod_mono_right (subset_univ K)))
  have hvnonneg t (ht : t ∈ Icc c d) (x : φ.Carrier) : 0 ≤ v t x :=
    hv0 t (hJ t ht) (hφ t ht)
      ⟨r,hrT,hchart ⟨hcb.le.trans (hbd.le.trans hdr.le),le_rfl⟩,ht.2.trans_lt hdr⟩ x
  have heq t (ht : t ∈ Icc c d) :
      (F.kernel ⟨t,φ.times_subset (hφ t ht)⟩ T (hJ t ht).le p).real
        (φ.slice ⟨t,hφ t ht⟩ '' K) =
      ∫ x in K, v t x ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
    have hdens := hvμ t (hJ t ht) (hφ t ht)
      ⟨r,hrT,hchart ⟨hcb.le.trans (hbd.le.trans hdr.le),le_rfl⟩,ht.2.trans_lt hdr⟩
    change Measure.comap (φ.slice ⟨t,hφ t ht⟩)
      (F.kernel ⟨t,φ.times_subset (hφ t ht)⟩ T (hJ t ht).le p) = _ at hdens
    have hemb := φ.measurableEmbedding_slice (hφ t ht)
      (hacc ⟨t,φ.times_subset (hφ t ht)⟩)
    rw [Measure.real, ← hemb.comap_apply _ K, hdens,
      withDensity_apply _ hK.measurableSet]
    symm
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (hvnonneg t ht))
      (hclass.sliceSmooth t ht).continuous.measurable.aestronglyMeasurable
  have hb : b ∈ Icc c d := ⟨hcb.le,hbd.le⟩
  let ν := F.kernel ⟨b, φ.times_subset (hφ b hb)⟩ T (hJ b hb).le p
  let : ν.IsOpenPosMeasure := (Measure.isOpenPosMeasure_iff_support_eq_univ ν).mpr hsupport
  have hopen := φ.isOpenEmbedding_slice (hφ b hb)
    (hacc ⟨b, φ.times_subset (hφ b hb)⟩)
  have hpos : 0 < ν.real (φ.slice ⟨b,hφ b hb⟩ '' K) := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds ν (hopen.isOpenMap.image_mem_nhds hKq)).ne'
      (measure_ne_top _ _)
  let α := ∫ x in K, v b x ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric b)
  have hα : 0 < α := by rwa [heq b hb] at hpos
  have hmem : ∀ᶠ i in atTop, (time i : ℝ) ∈ Icc c d :=
    htime.eventually (Icc_mem_nhds hcb hbd)
  have ht := tendsto_nhdsWithin_iff.mpr ⟨htime,hmem⟩
  have hl := (hc b hb).tendsto.comp ht
  refine ⟨α/2,half_pos hα,?_⟩
  filter_upwards [hmem,hl.eventually (lt_mem_nhds (by change α/2 < α; linarith))] with i hi hmass
  refine ⟨hi,?_⟩
  rw [heq (time i) hi]
  exact hmass.le

end RicciFlow.VolumeDichotomy
