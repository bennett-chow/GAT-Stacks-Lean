/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LocalMassTransfer
import RicciFlow.Bamler.MetricFlow.KernelAmbientSmallCost
import RicciFlow.Bamler.MetricFlow.MassDistributionLocal
import RicciFlow.Bamler.MetricFlow.BackwardCoupling
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
/-! # Vanishing cost for a fixed family of ambient embeddings
Once the embeddings satisfy the cross bound on reference good sets, every
finite-variance tested flow with support inclusion has vanishing coupling cost.
The family is held fixed while the tested flow varies.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Fixed ambient embeddings built from reference good sets have vanishing canonical
coupling cost for every finite-variance flow with the required reference support. -/
theorem ConjugateHeatFlow.tendsto_ambient_cost_of_reference_good_sets
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    (hsupport : (μ.probability t₀ : Measure (F.Slice t₀)).support ⊆
      (ν.probability t₀ : Measure (F.Slice t₀)).support)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hge : ∀ᶠ i in l, t₀ ≤ t i)
    (δ : ι → ℝ) (hδ0 : Tendsto δ l (𝓝 0))
    (W : ∀ i, Set (F.Slice (t i))) (hW : ∀ i, IsClosed (W i))
    (hmass : ∀ i, (ν.probability (t i) : Measure (F.Slice (t i))) (W i)ᶜ ≤
      ENNReal.ofReal (δ i))
    (e : ∀ i, Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)))
    (hc : ∀ i x y, y ∈ W i → ENNReal.ofReal (dist ((e i).left x) ((e i).right y)) ≤
      wassersteinOnePrimal (Measure.dirac x).toProbabilityMeasure
        (F.kernelProbability (s i) (t i) (hst i) y) + ENNReal.ofReal (δ i)) :
    Tendsto (fun i => ∫⁻ p, edist ((e i).left p.1) ((e i).right p.2)
      ∂μ.backwardCoupling F (s i) (t i) (hst i)) l (𝓝 0) := by
  obtain ⟨V, hV⟩ := μ.eventually_variance_le_of_tendsto_from_future
    F hF t₀ hfin l t ht hge
  have htime : Tendsto (fun i => (t i : ℝ) - s i) l (𝓝 0) := by
    simpa only [sub_self] using ht.sub hs
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨η, hη, hηhalf, hsmall⟩ := exists_kernel_ambient_cost_scale H V hrR
  obtain ⟨γ, hγ, htransfer⟩ :=
    ν.exists_pos_eventually_compl_thickening_bound_of_other F μ t₀ hsupport hη hη
  have htrans := (tendsto_subtype_rng.mpr ht).eventually htransfer
  filter_upwards [hV, hge, htrans, htime.eventually (gt_mem_nhds hη),
    hδ0.eventually (gt_mem_nhds (lt_min hη hγ))] with i hVi hgei htransi htimei hδi
  have hδle : δ i ≤ η := hδi.le.trans (min_le_left _ _)
  have hγle : δ i ≤ γ := hδi.le.trans (min_le_right _ _)
  have hμmass := htransi hgei (W i) (hW i)
    ((hmass i).trans (ENNReal.ofReal_le_ofReal hγle))
  have hb := F.kernel_ambient_total_cost_thickening_le hF (hst i)
    (μ.probability (t i)) (e i).left (e i).right (e i).isometry_right
      hηhalf htimei.le hμmass.le hVi
      (fun x y hy => (hc i x y hy).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hδle)))
  have hm : Measurable (fun p : F.Slice (s i) × F.Slice (t i) =>
      edist ((e i).left p.1) ((e i).right p.2)) :=
    measurable_edist.comp
      (((e i).isometry_left.continuous.measurable.comp measurable_fst).prodMk
        ((e i).isometry_right.continuous.measurable.comp measurable_snd))
  rw [μ.lintegral_backwardCoupling F (s i) (t i) (hst i) _ hm]
  exact (hb.trans_lt (hsmall.trans (by simpa using hrε))).le
end Bamler.MetricFlow
