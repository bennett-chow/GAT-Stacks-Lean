/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartCompactMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartMovingMetric
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties

/-! # Positive distinguished mass of a regular chart core at varying times -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance] borelOf borelSpace_borelOf
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- At varying interior times, the stage volumes of an actual compact chart
image approach its Riemannian volume at the limit time. -/
theorem ConvergenceChart.tendsto_volume_image_at_tendsto_time (K : ConvergenceChart P C J)
    {r : ℕ → ℝ} {t : ℝ} (ht : t ∈ interior K.lim.times) (hr : Tendsto r atTop (𝓝 t))
    {L : Set K.lim.Carrier} (hL : IsCompact L) :
    Tendsto (fun n => riemannianVolumeMeasure (𝓡 (K.chart n).dim) (K.chart n).Carrier
      ((K.chart n).metric (r n)) (K.toCarrier n '' L)) atTop
        (𝓝 (riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric t) L)) := by
  classical
  let g := K.lim.metric t
  let gs n := K.pulledMetricAt n (r n)
  have Hs : MetricCInfConvergenceOnCompacts gs g g := K.metricCInf_at_tendsto_time ht hr
  let μ := riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hmetric : TendstoUniformlyOn (fun n x => metricDerivNorm 0 (gs n) g g x)
      (fun _ => 0) atTop L := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_atTop.mpr (Hs L hL 0 ε hε)] with n hn x hx
    have hnon : 0 ≤ metricDerivNorm 0 (gs n) g g x := Real.sqrt_nonneg _
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hnon]
    exact (derivNorm_le_sup hL le_rfl (gs n) g g hx).trans_lt hn
  have hvol := tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm gs g
    hL.measurableSet hmetric (fs := fun _ _ => 1) (f := fun _ => 1)
    (fun _ => 1) (Eventually.of_forall fun _ => aemeasurable_const)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl)
    (by simpa only [lintegral_const,Measure.restrict_apply_univ,one_mul] using
      (hL.measure_lt_top (μ := μ)).ne) (Eventually.of_forall fun _ => tendsto_const_nhds)
  simp only [lintegral_const,Measure.restrict_apply_univ,one_mul] at hvol
  apply hvol.congr'
  filter_upwards [K.eventually_embedding] with n hn
  have hg : gs n = localPullMetric ((K.chart n).metric (r n)) (K.toCarrier n) hn.2.2 := by
    simp only [gs,ConvergenceChart.pulledMetricAt,dite_eq_left hn.2.2]
  exact Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (gs n) _ (K.toCarrier n) hn.2.2 hn.2.1
    (by intro x v w; rw [hg]; exact localPullMetric_inner _ _ _ x v w) hL.measurableSet

/-- Every compact carrier set with interior captures a uniform positive share
of the true stage probability along arbitrary converging interior times. -/
theorem ConvergenceChart.eventually_chartImageMass_pos_at_tendsto_time (K : ConvergenceChart P C J)
    (hS : Setting P C J H) {r : ℕ → ℝ} {t : ℝ} (ht : t ∈ interior K.lim.times)
    (hr : Tendsto r atTop (𝓝 t)) {L : Set K.lim.Carrier} (hL : IsCompact L)
    (hne : (interior L).Nonempty) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ n in atTop,
      δ < chartImageMass (P (some n)).conjugate (K.chart n) (r n) (K.toCarrier n '' L) := by
  classical
  obtain ⟨a,b,hab,hwin⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds ht)
  obtain ⟨c,hac,hct⟩ := exists_between hab.1
  obtain ⟨d,htd,hdb⟩ := exists_between hab.2
  have hJ : Icc c d ⊆ interior K.lim.times := fun _ h => hwin
    ⟨hac.trans_le h.1,h.2.trans_lt hdb⟩
  let Z := Icc c d ×ˢ L
  have hZ : IsCompact Z := isCompact_Icc.prod hL
  have hZi : Z ⊆ {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times} :=
    fun z hz => hJ hz.1
  let v := fun o => nonterminalDensity (hS.ordConnected_times o) (P o).conjugate
  let f := pullFun K.lim id (v none)
  have hf : ContinuousOn f Z := fun z hz => (K.lim.contMDiffAt_pullFun_nonterminalDensity
    _ (P none).conjugate (hJ hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hmin⟩ := hZ.exists_isMinOn
    (nonempty_Icc.mpr (hct.trans htd).le |>.prod (hne.mono interior_subset)) hf
  have hc₀ : 0 < f z := K.lim.pullFun_nonterminalDensity_pos _ _ (hJ hz.1)
  let a₀ := f z / 2
  have ha₀ : 0 < a₀ := half_pos hc₀
  let μ := riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric t)
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have hμ : 0 < μ L :=
    (isOpen_interior.measure_pos μ hne).trans_le (measure_mono interior_subset)
  obtain ⟨b₀,hb₀,hb⟩ := exists_between hμ
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_interior.preimage continuous_fst)).mp (K.nonterminalDensity_tendsto hS).1 Z hZi hZ
  let δ := ENNReal.ofReal a₀ * b₀
  have hδ : 0 < δ := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ha₀).ne' hb₀.ne'
  obtain ⟨η,hη,hηδ⟩ := exists_between hδ
  refine ⟨η,hη,?_⟩
  filter_upwards [K.eventually_embedding,hr.eventually (Icc_mem_nhds hct htd),
    Metric.tendstoUniformlyOn_iff.mp hu a₀ ha₀,
    (K.tendsto_volume_image_at_tendsto_time ht hr hL).eventually_const_lt hb]
      with n hn htime hdist hvol
  let L' := K.toCarrier n '' L
  have hL' : IsCompact L' := hL.image hn.2.2.contMDiff.continuous
  have hst := interior_mono hn.1 (hJ htime)
  rw [chartImageMass_eq_lintegral _ _ (hS.ordConnected_times _) hst hL']
  refine hηδ.trans_le ((mul_le_mul' le_rfl hvol.le).trans ?_)
  rw [← Measure.restrict_apply_univ,← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hL'.measurableSet] with y hy
  obtain ⟨x,hx,rfl⟩ := hy
  have hb' := hmin (show (r n,x) ∈ Z from ⟨htime,hx⟩)
  have hd' := hdist (r n,x) ⟨htime,hx⟩
  change dist (f (r n,x)) (pullFun (K.chart n) (K.toCarrier n) (v _) (r n,x)) < a₀ at hd'
  apply ENNReal.ofReal_le_ofReal
  change f z ≤ f (r n,x) at hb'
  change a₀ ≤ (pullFun (K.chart n) (K.toCarrier n) (v _) (r n,x))
  rw [Real.dist_eq] at hd'
  dsimp only [a₀] at hd' ⊢
  linarith [(abs_lt.mp hd').2]

end Bamler.MetricFlow.SmoothConvergence
