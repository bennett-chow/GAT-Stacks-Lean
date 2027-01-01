/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import RicciFlow.Geometry.Metric.Convergence.RelativeToStage
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Parameter
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-! # Spatial smooth convergence at varying interior chart times -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A regular chart's spatial metrics at converging interior times converge with
all covariant derivatives on each compact set in the fixed limiting metric. -/
theorem RegularChart.metricCInf_at_tendsto_time (φ : F.RegularChart) {r : ℕ → ℝ} {t : ℝ}
    (ht : t ∈ interior φ.times) (hr : Tendsto r atTop (𝓝 t)) :
    MetricCInfConvergenceOnCompacts (fun n => φ.metric (r n)) (φ.metric t) (φ.metric t) := by
  obtain ⟨a,b,hab,hwin⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨c,hac,hct⟩ := exists_between hab.1
  obtain ⟨d,htd,hdb⟩ := exists_between hab.2
  have hcd := hct.trans htd
  let hs := φ.isRicciFlowOn.locallySmooth c (hwin ⟨hac,hct.trans hab.2⟩)
    d (hwin ⟨hab.1.trans htd,hdb⟩) hcd.le
  intro K hK p ε hε
  have hc : ContinuousOn (fun s => metricDerivNormSupOn K p (φ.metric s)
      (φ.metric t) (φ.metric t)) (Icc c d) := by
    apply metricDerivNormSupOn_continuousOn φ.metric (fun _ => φ.metric t)
      (fun _ => φ.metric t) (U := univ) _ hK (subset_univ _) p
    intro x _
    exact ⟨(extChartAt _ x).target,isOpen_extChartAt_target x,mem_extChartAt_target x,
      Subset.rfl,fun i j => by
        have hmain := chartGramOnE_joint_contDiffOn φ.metric (Icc c d) hs.contMDiffOn x i j
        have hfix := (chartGramOnE_contDiffOn (φ.metric t) x i j).comp
          (contDiffOn_snd (s := Icc c d ×ˢ (extChartAt _ x).target)) (fun _ hz => hz.2)
        exact ⟨hmain,hfix,hfix⟩⟩
  have hh := (hc.continuousAt (Icc_mem_nhds hct htd)).tendsto.comp hr
  rw [metricDerivNormSupOn_self] at hh
  exact eventually_atTop.mp (hh.eventually_lt_const hε)

namespace SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- Spatial pullback along the comparison chart, extended at the finitely
many indices for which its map fails to be a local diffeomorphism. -/
def ConvergenceChart.pulledMetricAt (K : ConvergenceChart P C J) (n : ℕ) (s : ℝ) :
    SmoothRiemannianMetric (𝓡 K.lim.dim) K.lim.Carrier := by
  classical
  exact if h : IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart n).dim) ∞ (K.toCarrier n)
    then localPullMetric ((K.chart n).metric s) (K.toCarrier n) h else K.lim.metric s

/-- At a varying interior time the true pulled-back stage metrics converge in
the fixed reference metric of the limit slice. The fallback value is immaterial
on the eventual set where the chart maps are smooth open embeddings. -/
theorem ConvergenceChart.metricCInf_at_tendsto_time (K : ConvergenceChart P C J)
    {r : ℕ → ℝ} {t : ℝ} (ht : t ∈ interior K.lim.times) (hr : Tendsto r atTop (𝓝 t)) :
    MetricCInfConvergenceOnCompacts (fun n => K.pulledMetricAt n (r n))
      (K.lim.metric t) (K.lim.metric t) := by
  apply MetricCInfConvergenceOnCompacts.of_stage_relative
    (B := fun n => K.lim.metric (r n)) (K.lim.metricCInf_at_tendsto_time ht hr)
  obtain ⟨a,b,hab,hwin⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨c,hac,hct⟩ := exists_between hab.1
  obtain ⟨d,htd,hdb⟩ := exists_between hab.2
  intro L hL p ε hε
  filter_upwards [K.metric_tendsto L hL c d (fun _ h => hwin
    ⟨hac.trans_le h.1,h.2.trans_lt hdb⟩) p ε hε,hr.eventually (Icc_mem_nhds hct htd)] with n hn hs
  obtain ⟨h,hb⟩ := hn
  intro x hx j hj
  rw [show K.pulledMetricAt n (r n) = localPullMetric ((K.chart n).metric (r n))
    (K.toCarrier n) h by simp only [pulledMetricAt,dite_eq_left h]]
  exact (derivNorm_le_sup hL hj _ _ _ hx).trans (hb _ hs).le

end SmoothConvergence
end Bamler.MetricFlow
