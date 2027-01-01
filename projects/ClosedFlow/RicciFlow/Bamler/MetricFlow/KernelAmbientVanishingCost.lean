/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.KernelAmbientSmallCost
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
/-! # Vanishing ambient coupling cost from vanishing exceptional mass -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- In a fixed family of ambients, vanishing exceptional terminal mass,
eventually bounded self variance and vanishing time and gluing errors force
vanishing total kernel transport cost. No limiting slice or support condition
is required. -/
theorem tendsto_kernel_ambient_cost_of_vanishing_bad_mass
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (μ : ∀ i, ProbabilityMeasure (F.Slice (t i)))
    {V : ℝ≥0} (hV : ∀ᶠ i in l,
      metricVariance (μ i : Measure (F.Slice (t i))) (μ i) ≤ (V : ℝ≥0∞))
    (htime : Tendsto (fun i => (t i : ℝ) - s i) l (𝓝 0))
    (δ : ι → ℝ) (hδ : Tendsto δ l (𝓝 0))
    (W : ∀ i, Set (F.Slice (t i)))
    (hmass : Tendsto (fun i => (μ i : Measure (F.Slice (t i))) (W i)ᶜ) l (𝓝 0))
    (e : ∀ i, Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)))
    (hc : ∀ i x y, y ∈ W i → ENNReal.ofReal (dist ((e i).left x) ((e i).right y)) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability (s i) (t i) (hst i) y) + ENNReal.ofReal (δ i)) :
    Tendsto (fun i => ∫⁻ y, ∫⁻ x, edist ((e i).left x) ((e i).right y)
      ∂F.kernel (s i) (t i) (hst i) y ∂(μ i : Measure (F.Slice (t i)))) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨η, hη, hηhalf, hsmall⟩ := exists_kernel_ambient_cost_scale H V hrR
  filter_upwards [hV, htime.eventually (gt_mem_nhds hη),
    hδ.eventually (gt_mem_nhds hη),
    hmass.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with i hVi hti hδi hmi
  have hm : (μ i : Measure (F.Slice (t i))) (Metric.thickening η (W i))ᶜ ≤
      ENNReal.ofReal η :=
    (measure_mono (compl_subset_compl.mpr (Metric.self_subset_thickening hη (W i)))).trans hmi.le
  have hb := F.kernel_ambient_total_cost_thickening_le hF (hst i) (μ i)
    (e i).left (e i).right (e i).isometry_right hηhalf hti.le hm hVi
    (fun x y hy => (hc i x y hy).trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hδi.le)))
  exact (hb.trans_lt (hsmall.trans (by simpa using hrε))).le
end Bamler.MetricFlow
