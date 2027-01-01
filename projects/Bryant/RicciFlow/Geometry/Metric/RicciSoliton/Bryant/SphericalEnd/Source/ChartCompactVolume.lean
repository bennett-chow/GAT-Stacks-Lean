/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Metric.DerivativeENorm
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence

/-! # Physical volumes of compact sets under smooth convergence charts

Bamler II, Theorem 9.21(a), controls the metric in the chart coordinates.
The zero-jet estimate and convergence of Riemannian volume densities give
convergence of the original volumes of the chart images, for any compact set.
-/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.MetricFlow.SmoothConvergence
universe u v
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance] borelOf borelSpace_borelOf
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
variable {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- Bounded pointwise-convergent observables have convergent integrals on the
moving images of every compact set in the convergence chart. -/
theorem ConvergenceChart.tendsto_setLIntegral_compact_image_of_bound (K : ConvergenceChart P C J)
    {t : ℝ} (ht : t ∈ K.lim.times) {L : Set K.lim.Carrier} (hL : IsCompact L)
    (e : ∀ n : ℕ, (K.chart n).Carrier → ℝ≥0∞) (f : K.lim.Carrier → ℝ≥0∞)
    (he : ∀ᶠ n in atTop, Measurable (e n))
    (c : ℝ≥0) (hb : ∀ᶠ n in atTop, ∀ x ∈ L, e n (K.toCarrier n x) ≤ c)
    (hp : ∀ x ∈ L, Tendsto (fun n => e n (K.toCarrier n x)) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫⁻ p in K.toCarrier n '' L, e n p
        ∂riemannianVolumeMeasure (𝓡 (K.chart n).dim) (K.chart n).Carrier ((K.chart n).metric t))
      atTop (𝓝 (∫⁻ p in L, f p ∂riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier
        (K.lim.metric t))) := by
  classical
  let g := K.lim.metric t
  let gn := fun n => if h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart n).dim) ∞
      (K.toCarrier n) then localPullMetric ((K.chart n).metric t) (K.toCarrier n) h else g
  have hm : TendstoUniformlyOn (fun n x => metricDerivNorm 0 (gn n) g g x)
      (fun _ => 0) atTop L := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hwin : Icc t t ⊆ K.lim.times := fun _ h => le_antisymm h.2 h.1 ▸ ht
    filter_upwards [K.metric_tendsto L hL t t hwin 0 ε hε] with n hn x hx
    obtain ⟨h,he⟩ := hn
    have hb := he t (left_mem_Icc.mpr le_rfl)
    have hdiff : metricDerivNorm 0 (gn n) g g x ≤ metricDerivNormSupOn L 0 (gn n) g g := by
      obtain ⟨B,_,hB⟩ := metricDerivNorm_bddOn hL 0 (gn n) g g
      have hbdd : BddAbove {r : ℝ | ∃ j : ℕ, j ≤ 0 ∧
          ∃ y ∈ L, metricDerivNorm j (gn n) g g y = r} :=
        ⟨B,fun _ ⟨j,hj,y,hy,e⟩ => e ▸ hB j hj y hy⟩
      exact le_csSup hbdd ⟨0,le_rfl,x,hx,rfl⟩
    have hnon : 0 ≤ metricDerivNorm 0 (gn n) g g x := Real.sqrt_nonneg _
    rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hnon]
    exact hdiff.trans_lt (by simpa only [gn,dite_eq_left h,g] using hb)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hlim := tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm gn g
    hL.measurableSet hm (fs := fun n x => e n (K.toCarrier n x)) (f := f) (fun _ => (c : ℝ≥0∞))
    (by filter_upwards [he,K.eventually_embedding] with n hn hd
        exact (hn.comp hd.2.2.contMDiff.continuous.measurable).aemeasurable)
    (hb.mono fun _ hn => (ae_restrict_mem hL.measurableSet).mono fun _ hx => hn _ hx)
    (by rw [lintegral_const,Measure.restrict_apply_univ]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top hL.measure_lt_top.ne)
    ((ae_restrict_mem hL.measurableSet).mono fun _ hx => hp _ hx)
  refine hlim.congr' ?_
  filter_upwards [K.eventually_embedding] with n hn
  rw [show gn n = localPullMetric ((K.chart n).metric t) (K.toCarrier n) hn.2.2 by
    simp only [gn,dite_eq_left hn.2.2]]
  exact (Geometry.Measure.setLIntegral_image_of_injective_local_isometry
    _ _ _ hn.2.2 hn.2.1 (localPullMetric_inner _ _ _) L (e n)).symm

/-- The unit-bounded form of convergence on compact images. -/
theorem ConvergenceChart.tendsto_setLIntegral_compact_image (K : ConvergenceChart P C J)
    {t : ℝ} (ht : t ∈ K.lim.times) {L : Set K.lim.Carrier} (hL : IsCompact L)
    (e : ∀ n : ℕ, (K.chart n).Carrier → ℝ≥0∞) (f : K.lim.Carrier → ℝ≥0∞)
    (he : ∀ᶠ n in atTop, Measurable (e n))
    (hb : ∀ᶠ n in atTop, ∀ x ∈ L, e n (K.toCarrier n x) ≤ 1)
    (hp : ∀ x ∈ L, Tendsto (fun n => e n (K.toCarrier n x)) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫⁻ p in K.toCarrier n '' L, e n p
        ∂riemannianVolumeMeasure (𝓡 (K.chart n).dim) (K.chart n).Carrier ((K.chart n).metric t))
      atTop (𝓝 (∫⁻ p in L, f p ∂riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier
        (K.lim.metric t))) :=
  K.tendsto_setLIntegral_compact_image_of_bound ht hL e f he 1 (by simpa using hb) hp

/-- The physical volume of the images of a compact set tends to its actual
limit volume. The set need not have a boundary of zero measure. -/
theorem ConvergenceChart.tendsto_volume_compact_image (K : ConvergenceChart P C J)
    {t : ℝ} (ht : t ∈ K.lim.times) {L : Set K.lim.Carrier} (hL : IsCompact L) :
    Tendsto (fun n => riemannianVolumeMeasure (𝓡 (K.chart n).dim) (K.chart n).Carrier
      ((K.chart n).metric t) (K.toCarrier n '' L)) atTop
      (𝓝 (riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric t) L)) := by
  simpa only [lintegral_const,one_mul,Measure.restrict_apply_univ] using
    K.tendsto_setLIntegral_compact_image ht hL (fun _ _ => 1) (fun _ => 1)
      (Eventually.of_forall fun _ => measurable_const) (Eventually.of_forall fun _ _ _ => le_rfl)
      (fun _ _ => tendsto_const_nhds)

end Bamler.MetricFlow.SmoothConvergence
