/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCompactVolume
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartRegularDensity

/-! # Conjugate probability of a compact core in a moving smooth chart

At any interior chart time, the genuine conjugate probabilities of the compact
chart images converge. Smooth convergence of the densities on compacta and the
zero-jet convergence of the metrics are both used.
-/
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance] borelOf borelSpace_borelOf
universe u v
variable {T : Set ℝ} {F : MetricFlow.{u} T}

/-- Mass on the actual flow slice of a set in the chart, extended by zero off chart times. -/
def chartImageMass (μ : F.ConjugateHeatFlow) (φ : F.RegularChart) (t : ℝ)
    (L : Set φ.Carrier) : ℝ≥0∞ := by
  classical
  exact if h : t ∈ φ.times then
    (μ.probability ⟨t,φ.times_subset h⟩).toMeasure (φ.slice ⟨t,h⟩ '' L) else 0

private theorem interior_time_facts (φ : F.RegularChart) (hT : T.OrdConnected)
    {t : ℝ} (ht : t ∈ interior φ.times) :
    t ∈ φ.openTimes ∧ ¬ IsGreatest T t ∧ IsLeftAccumulationTime T t := by
  have hnh := mem_interior_iff_mem_nhds.mp ht
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnh
  obtain ⟨a',ha',hat⟩ := exists_between hab.1
  obtain ⟨b',htb,hb'⟩ := exists_between hab.2
  refine ⟨⟨interior_subset ht,mem_nhdsWithin_of_mem_nhds hnh⟩,?_,?_⟩
  · exact fun h => (not_le_of_gt htb) (h.2 (φ.times_subset (hsub ⟨hab.1.trans htb,hb'⟩)))
  · exact isLeftAccumulationTime_of_ordConnected hT ⟨t,φ.times_subset (interior_subset ht)⟩
      ⟨⟨a',φ.times_subset (hsub ⟨ha',hat.trans hab.2⟩)⟩,hat⟩

/-- The chart expression for the actual probability of a compact set. -/
theorem chartImageMass_eq_lintegral (μ : F.ConjugateHeatFlow) (φ : F.RegularChart)
    (hT : T.OrdConnected) {t : ℝ} (ht : t ∈ interior φ.times)
    {L : Set φ.Carrier} (hL : IsCompact L) :
    chartImageMass μ φ t L = ∫⁻ x in L, ENNReal.ofReal
      (pullFun φ id (nonterminalDensity hT μ) (t,x))
      ∂riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t) := by
  obtain ⟨ho,hm,ha⟩ := interior_time_facts φ hT ht
  have he := φ.measurableEmbedding_slice (interior_subset ht) ha
  simp only [chartImageMass,dite_eq_left (interior_subset ht)]
  rw [← he.comap_apply,comap_eq_withDensity_nonterminalDensity hT μ φ ho hm,
    withDensity_apply _ hL.measurableSet]
  simp only [pullFun,dite_eq_left (interior_subset ht), id_eq]

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
variable {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- Conjugate mass transfer on a compact core of any smooth convergence chart. -/
theorem ConvergenceChart.tendsto_chartImageMass (K : ConvergenceChart P C J) (hS : Setting P C J H)
    {t : ℝ} (ht : t ∈ interior K.lim.times) {L : Set K.lim.Carrier} (hL : IsCompact L) :
    Tendsto (fun n => chartImageMass (P (some n)).conjugate (K.chart n) t (K.toCarrier n '' L))
      atTop (𝓝 (chartImageMass (P none).conjugate K.lim t L)) := by
  classical
  let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
  let fn := fun n (x : (K.chart n).Carrier) => pullFun (K.chart n) id (v (some n)) (t,x)
  let f := fun x : K.lim.Carrier => pullFun K.lim id (v none) (t,x)
  have hs : ∀ᶠ n in atTop, t ∈ interior (K.chart n).times :=
    K.eventually_embedding.mono fun _ h => interior_mono h.1 ht
  have he : ∀ᶠ n in atTop, Measurable (fun x => ENNReal.ofReal (fn n x)) := by
    filter_upwards [hs] with n hn
    obtain ⟨ho,hm,_⟩ := interior_time_facts (K.chart n) (hS.ordConnected_times _) hn
    simpa only [fn,pullFun,dite_eq_left (interior_subset hn),id_eq,v,Function.comp_def] using
      ENNReal.measurable_ofReal.comp
        (continuous_nonterminalDensity (hS.ordConnected_times _) _ (K.chart n) ho hm).measurable
  let B := ({t} : Set ℝ) ×ˢ L
  have hB : IsCompact B := isCompact_singleton.prod hL
  have hsub : B ⊆ {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times} :=
    fun z hz => by
      change z.1 ∈ interior K.lim.times
      simpa only [mem_singleton_iff.mp hz.1] using ht
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  have hl := (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_interior.preimage continuous_fst)).mp (K.nonterminalDensity_tendsto hS).1 B hsub hB
  have hc : ContinuousOn f L := fun x _ =>
    ((K.lim.contMDiffAt_pullFun_nonterminalDensity _ (P none).conjugate
      (z := (t,x)) ht).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨b,hb⟩ := hL.bddAbove_image hc
  let c := (b+1).toNNReal
  have hbound : ∀ᶠ n in atTop, ∀ x ∈ L, ENNReal.ofReal (fn n (K.toCarrier n x)) ≤ c := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl 1 zero_lt_one] with n hn x hx
    have hd := hn (t,x) ⟨rfl,hx⟩
    change dist (f x) (fn n (K.toCarrier n x)) < 1 at hd
    have hbx : f x ≤ b := hb (mem_image_of_mem f hx)
    rw [Real.dist_eq] at hd
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.mp hd).1] : fn n _ ≤ b+1)
  have hp (x : K.lim.Carrier) (_ : x ∈ L) : Tendsto
      (fun n => ENNReal.ofReal (fn n (K.toCarrier n x))) atTop (𝓝 (ENNReal.ofReal (f x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((K.nonterminalDensity_tendsto hS).1.tendsto_at (a := (t,x)) ht)
  rw [chartImageMass_eq_lintegral _ _ (hS.ordConnected_times none) ht hL]
  apply (K.tendsto_setLIntegral_compact_image_of_bound (interior_subset ht) hL _ _ he c
    hbound hp).congr'
  filter_upwards [hs,K.eventually_embedding] with n hn hd
  exact (chartImageMass_eq_lintegral _ _ (hS.ordConnected_times (some n)) hn
    (hL.image hd.2.2.contMDiff.continuous)).symm

end Bamler.MetricFlow.SmoothConvergence
