/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.LocalMassTransfer
import RicciFlow.Bamler.MetricFlow.TimeContinuityCriteria
/-! # Transfer of continuity between conjugate heat flows
A full-support reference flow tests continuity of every finite-variance flow.
The stronger support-inclusion version is proved first through actual ambient
coupling costs. The embeddings here may depend on the second flow and tolerance.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Mean-gap convergence for one flow gives actual small-cost ambients for another
whose reference support is contained in that of the first flow. -/
theorem ConjugateHeatFlow.eventually_exists_ambient_small_cost_of_other_mean_gap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν μ : F.ConjugateHeatFlow) (t₀ : I)
    (hνfin : ∀ T, metricVariance (ν.probability T : Measure (F.Slice T))
      (ν.probability T) ≠ ∞)
    (hμfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    (hsupport : (μ.probability t₀ : Measure (F.Slice t₀)).support ⊆
      (ν.probability t₀ : Measure (F.Slice t₀)).support)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hge : ∀ᶠ i in l, t₀ ≤ t i)
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (ν.probability (t i) : Measure (F.Slice (t i)))
        (ν.probability (t i))).toReal -
      (metricMeanDistance (ν.probability (s i) : Measure (F.Slice (s i)))
        (ν.probability (s i))).toReal) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ e : Metric.CommonEmbedding (F.Slice (s i)) (F.Slice (t i)),
      (∫⁻ p, edist (e.left p.1) (e.right p.2)
        ∂μ.backwardCoupling F (s i) (t i) (hst i)) < ENNReal.ofReal ε ∧
      e.cost (μ.probability (s i)) (μ.probability (t i)) ≤
        ∫⁻ p, edist (e.left p.1) (e.right p.2)
          ∂μ.backwardCoupling F (s i) (t i) (hst i) := by
  obtain ⟨V, hV⟩ := μ.eventually_variance_le_of_tendsto_from_future
    F hF t₀ hμfin l t ht hge
  obtain ⟨δ, hδ, _, hproduce⟩ := exists_kernel_ambient_with_small_cost H V hε
  obtain ⟨γ, hγ, htransfer⟩ :=
    ν.exists_pos_eventually_compl_thickening_bound_of_other F μ t₀ hsupport hδ hδ
  have hgood := ν.eventually_exists_closed_good_set_transportGap
    F hF t₀ hνfin l s t hst hs ht hge hmean (lt_min hδ hγ)
  have htime : Tendsto (fun i => (t i : ℝ) - s i) l (𝓝 0) := by
    simpa only [sub_self] using ht.sub hs
  have htrans := (tendsto_subtype_rng.mpr ht).eventually htransfer
  filter_upwards [hV, hgood, htime.eventually (gt_mem_nhds hδ), htrans, hge]
    with i hVi hi htimei htransi hgei
  obtain ⟨W, hWclosed, hWne, hWmass, hWgap⟩ := hi
  obtain ⟨Z, mZ, f, g, hf, hg, _, hcost⟩ :=
    hproduce F (s i) (t i) (hst i) hWne hδ le_rfl
      (fun x hx y hy => (hWgap x hx y hy).trans
        (min_le_left δ γ))
  let e := Metric.CommonEmbedding.ofIsometries hf hg
  have hmass := htransi hgei W hWclosed
    (hWmass.trans (ENNReal.ofReal_le_ofReal (min_le_right δ γ)))
  have hsmall := hcost (μ.probability (t i)) hF htimei.le hVi hmass.le
  have hm : Measurable (fun p : F.Slice (s i) × F.Slice (t i) =>
      edist (e.left p.1) (e.right p.2)) :=
    measurable_edist.comp
      ((e.isometry_left.continuous.measurable.comp measurable_fst).prodMk
        (e.isometry_right.continuous.measurable.comp measurable_snd))
  refine ⟨e, ?_, wassersteinOnePrimal_map_le_coupling_cost
    (μ.probability (s i)) (μ.probability (t i))
      (μ.backwardCoupling_isCoupling F (s i) (t i) (hst i))
      e.isometry_left e.isometry_right⟩
  rw [μ.lintegral_backwardCoupling F (s i) (t i) (hst i) _ hm]
  exact hsmall
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A reference mean gap tending to zero gives GW1 convergence for every second
flow whose support at the reference time is contained in the reference support. -/
theorem ConjugateHeatFlow.tendsto_gromovWassersteinOne_of_other_mean_gap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν μ : F.ConjugateHeatFlow) (t₀ : I)
    (hνfin : ∀ T, metricVariance (ν.probability T : Measure (F.Slice T))
      (ν.probability T) ≠ ∞)
    (hμfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    (hsupport : (μ.probability t₀ : Measure (F.Slice t₀)).support ⊆
      (ν.probability t₀ : Measure (F.Slice t₀)).support)
    {ι : Type v} (l : Filter ι) (s t : ι → I) (hst : ∀ i, s i ≤ t i)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hge : ∀ᶠ i in l, t₀ ≤ t i)
    (hmean : Tendsto (fun i =>
      (metricMeanDistance (ν.probability (t i) : Measure (F.Slice (t i)))
        (ν.probability (t i))).toReal -
      (metricMeanDistance (ν.probability (s i) : Measure (F.Slice (s i)))
        (ν.probability (s i))).toReal) l (𝓝 0))
 :
    Tendsto (fun i => gromovWassersteinOne (μ.probability (s i)) (μ.probability (t i)))
      l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  filter_upwards [ν.eventually_exists_ambient_small_cost_of_other_mean_gap
    F hF μ t₀ hνfin hμfin hsupport l s t hst hs ht hge hmean hrR] with i hi
  obtain ⟨e, hcost, hmap⟩ := hi
  exact (gromovWassersteinOne_le_cost _ _ e).trans
    (hmap.trans ((hcost.trans (by simpa using hrε)).le))
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Mean continuity transfers between finite-variance conjugate heat flows when
the target support at the reference time is contained in the reference support. -/
theorem ConjugateHeatFlow.continuousAt_mean_of_other_support_subset
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν μ : F.ConjugateHeatFlow) (t₀ : I)
    (hνfin : ∀ T, metricVariance (ν.probability T : Measure (F.Slice T))
      (ν.probability T) ≠ ∞)
    (hμfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    (hsupport : (μ.probability t₀ : Measure (F.Slice t₀)).support ⊆
      (ν.probability t₀ : Measure (F.Slice t₀)).support)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀) :
    ContinuousAt (fun t => (metricMeanDistance
      (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal) t₀ := by
  apply (μ.continuousAt_mean_iff_tendsto_gromovWassersteinOne F hF t₀ hμfin).mpr
  let s : I → I := fun t => min t t₀
  let t : I → I := fun t => max t t₀
  have hs : Tendsto s (𝓝 t₀) (𝓝 t₀) := by
    convert (tendsto_id (α := I) (x := 𝓝 t₀)).min
      (tendsto_const_nhds (x := t₀)) using 1 <;> simp [s]
  have ht : Tendsto t (𝓝 t₀) (𝓝 t₀) := by
    convert (tendsto_id (α := I) (x := 𝓝 t₀)).max
      (tendsto_const_nhds (x := t₀)) using 1 <;> simp [t]
  have hmean := (hc.tendsto.comp ht).sub (hc.tendsto.comp hs)
  simp only [sub_self] at hmean
  have h := ν.tendsto_gromovWassersteinOne_of_other_mean_gap F hF μ t₀ hνfin hμfin
    hsupport (𝓝 t₀) s t (fun i => min_le_max)
    (continuous_subtype_val.tendsto t₀ |>.comp hs)
    (continuous_subtype_val.tendsto t₀ |>.comp ht)
    (Eventually.of_forall fun _ => le_max_right _ _) hmean
  apply h.congr'
  apply Eventually.of_forall
  intro i
  change gromovWassersteinOne (μ.probability (min i t₀)) (μ.probability (max i t₀)) =
    gromovWassersteinOne (μ.probability i) (μ.probability t₀)
  rcases le_total i t₀ with hi | hi
  · rw [min_eq_left hi, max_eq_right hi]
  · rw [min_eq_right hi, max_eq_left hi]
    exact gromovWassersteinOne_comm _ _

/-- One finite-variance conjugate heat flow with full support at the reference
time tests mean continuity for every finite-variance conjugate heat flow. -/
theorem ConjugateHeatFlow.continuousAt_mean_of_other_fullSupport
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν μ : F.ConjugateHeatFlow) (t₀ : I)
    (hνfin : ∀ T, metricVariance (ν.probability T : Measure (F.Slice T))
      (ν.probability T) ≠ ∞)
    (hμfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    (hsupport : (ν.probability t₀ : Measure (F.Slice t₀)).support = univ)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀) :
    ContinuousAt (fun t => (metricMeanDistance
      (μ.probability t : Measure (F.Slice t)) (μ.probability t)).toReal) t₀ :=
  ν.continuousAt_mean_of_other_support_subset F hF μ t₀ hνfin hμfin
    (hsupport ▸ subset_univ _) hc
end Bamler.MetricFlow
