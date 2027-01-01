/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricConvergence
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Actual chart volumes under smooth convergence

Compact sets in a convergence chart have convergent volumes of their actual
stage images. This is the local volume-transfer input for the P-star slice
bound in Bamler III `Lem_tdrrm_h`; finite-family disjointness and atlas refinement
are separate obligations. No retained-time restriction is needed here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal Topology
universe u v

namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

/-- Volumes of actual stage images of a compact carrier set converge to the
limit chart's Riemannian volume, at every admitted chart time. -/
theorem ConvergenceChart.tendsto_volume_image_of_isCompact
    (K : ConvergenceChart P C J) {t : ℝ} (ht : t ∈ K.lim.times)
    {Q : Set K.lim.Carrier} (hQ : IsCompact Q) :
    Tendsto (fun i => riemannianVolumeMeasure (𝓡 (K.chart i).dim) (K.chart i).Carrier
      ((K.chart i).metric t) (K.toCarrier i '' Q)) atTop
      (𝓝 (riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric t) Q)) := by
  classical
  let : BorelSpace K.lim.Carrier := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  let gs : ℕ → SmoothRiemannianMetric (𝓡 K.lim.dim) K.lim.Carrier := fun i =>
    if h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart i).dim) ∞ (K.toCarrier i) then
      localPullMetric ((K.chart i).metric t) (K.toCarrier i) h
    else K.lim.metric t
  have hmetric : TendstoUniformlyOn
      (fun i x => metricDerivNorm 0 (gs i) (K.lim.metric t) (K.lim.metric t) x)
      (fun _ => 0) atTop Q := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [K.metric_tendsto Q hQ t t (by simpa using ht) 0 ε hε] with i hi
    obtain ⟨hd, hc⟩ := hi
    intro x hx
    have hg : gs i = localPullMetric ((K.chart i).metric t) (K.toCarrier i) hd := by
      simp only [gs, dite_eq_left hd]
    have hn : 0 ≤ metricDerivNorm 0 (gs i) (K.lim.metric t) (K.lim.metric t) x :=
      Real.sqrt_nonneg _
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn, hg]
    exact (derivNorm_le_sup hQ le_rfl _ _ _ hx).trans_lt (hc t ⟨le_rfl, le_rfl⟩)
  let μ := riemannianVolumeMeasure (𝓡 K.lim.dim) K.lim.Carrier (K.lim.metric t)
  let : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (K.lim.metric t)
  have hvol := tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm gs
    (K.lim.metric t) hQ.measurableSet hmetric (fs := fun _ _ => 1) (f := fun _ => 1)
    (fun _ => 1) (Eventually.of_forall fun _ => aemeasurable_const)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl)
    (by simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using
      (hQ.measure_lt_top (μ := μ)).ne)
    (Eventually.of_forall fun _ => tendsto_const_nhds)
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul] at hvol
  apply hvol.congr'
  filter_upwards [K.eventually_embedding] with i hi
  have hg : gs i = localPullMetric ((K.chart i).metric t) (K.toCarrier i) hi.2.2 := by
    simp only [gs, dite_eq_left hi.2.2]
  exact riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (gs i) ((K.chart i).metric t) (K.toCarrier i) hi.2.2 hi.2.1
    (by intro x v w; rw [hg]; exact localPullMetric_inner _ _ _ x v w) hQ.measurableSet

end Bamler.MetricFlow.SmoothConvergence
