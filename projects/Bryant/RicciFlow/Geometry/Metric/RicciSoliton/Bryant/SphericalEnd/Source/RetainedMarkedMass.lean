/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceMassCompactness
import RicciFlow.Bamler.MetricFlow.CorrespondenceRetainedSliceBound
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.MeasureTheory.Measure.WeakBallMass

/-! # A physical ball carrying a majority of the conjugate probability at a retained mark -/

open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Metric
open scoped ENNReal Topology
noncomputable section
universe u v
namespace Bamler.MetricFlowPair
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Recentered balls about converging marked points contain any prescribed fraction of
the finite-stage distinguished probability at every retained comparison time. -/
theorem ConvergesWithinOnCompacts.exists_eventually_large_marked_ball
    (h : ConvergesWithinOnCompacts P C J) (s : A) (hs : (s : ℝ) ∈ I none)
    (hJ : (s : ℝ) ∈ J) (hc : ∀ o, (s : ℝ) ∈ C.times o)
    (m : ∀ o, (P o).flow.Slice ⟨s, C.subset_domain o (hc o)⟩)
    (hm : Tendsto (fun n => C.embedding (some n) ⟨s, hc _⟩ (m (some n))) atTop
      (𝓝 (C.embedding none ⟨s, hc _⟩ (m none)))) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ R > 0, ∀ᶠ n in atTop,
      a < ((P (some n)).conjugate.probability ⟨s, C.subset_domain _ (hc _)⟩
        : Measure _) (ball (m (some n)) R) := by
  let Z := C.Space s
  let φ (o : Option ℕ) := C.embedding o ⟨s, hc o⟩
  let μ (o : Option ℕ) := (P o).conjugate.probability ⟨s, C.subset_domain o (hc o)⟩
  let η (o : Option ℕ) := (μ o).map (φ o)
  let z := φ none (m none)
  let D := C.restrictTime (inter_subset_left : A ∩ Icc (s : ℝ) s ⊆ A)
  have hw : Tendsto (fun n => wassersteinOnePrimal (η (some n)) (η none)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h s s (by simpa only [Icc_self, singleton_subset_iff] using hs)).2.2 (fun _ => bot_le)
    intro n
    exact D.wassersteinOnePrimal_le_fDistanceWithin_of_retained (some n) none _ _
      ⟨s, ⟨hc _, s.2, le_rfl, le_rfl⟩, hc _, s.2, le_rfl, le_rfl⟩ ⟨hJ, le_rfl, le_rfl⟩
  obtain ⟨b,hab,hb⟩ := exists_between ha
  obtain ⟨r, hr, hrμ⟩ := exists_pos_eventually_lt_measure_ball
    (μs := fun _ : ℕ => η none) (l := atTop) tendsto_const_nhds z
    hb
  obtain ⟨_, hlarge⟩ := hrμ.exists
  have hcost : Tendsto (fun n => (ENNReal.ofReal r)⁻¹ *
      wassersteinOnePrimal (η (some n)) (η none)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hw
      (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'))
  refine ⟨2*r+1, by linarith, ?_⟩
  filter_upwards [hcost.eventually_lt_const (tsub_pos_of_lt hab),
    hm.eventually (ball_mem_nhds z zero_lt_one)] with n hn hd
  have hm' : a < ((η (some n)) : Measure _) (ball z (2*r)) := by
    by_contra! hn'
    have hc' := measure_ball_le_measure_ball_add_wassersteinOnePrimal (η none) (η (some n)) z hr
    have hle := (add_le_add hn' hn.le)
    exact (not_lt_of_ge (hc'.trans (hle.trans_eq (add_tsub_cancel_of_le hab.le)))) hlarge
  have hin : ball z (2*r) ⊆ ball (φ (some n) (m (some n))) (2*r+1) := by
    intro y hy
    have hdist := dist_triangle y z (φ (some n) (m (some n)))
    exact hdist.trans_lt (add_lt_add hy (by simpa only [mem_ball, dist_comm] using hd))
  have hlarge' := hm'.trans_le (measure_mono hin)
  change a < ((μ (some n)).map (φ (some n))).toMeasure _ at hlarge'
  rwa [ProbabilityMeasure.toMeasure_map, Measure.map_apply
    (C.isometry_embedding (some n) _).continuous.measurable measurableSet_ball,
    (C.isometry_embedding (some n) _).preimage_ball] at hlarge'

end Bamler.MetricFlowPair
