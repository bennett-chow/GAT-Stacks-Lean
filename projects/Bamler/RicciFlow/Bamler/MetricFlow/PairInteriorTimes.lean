/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Actual source times near an interior limit time

Compact-time convergence eventually places each compact interval of the ambient
limit domain in the ambient source domains. The source pairs' null complements
and order-connected actual time sets then put the open interval in their actual
time domains. This applies to moving times converging to an interior limit time.

This supplies the source-domain step for the moving base times in
`Lem_conv_P_star` of Bamler, *Structure theory of non-collapsed limits of Ricci
flows* (arXiv 2009.03243v2). It makes no assertion at an excluded or terminal
endpoint and does not prove the parabolic-neighborhood convergence lemma itself.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

universe u v

namespace Bamler.MetricFlowPair

/-- A sequence approaching an interior ambient limit time eventually belongs to
the actual source time domains, provided those actual domains are intervals.
No interval assumption on the ambient limit domain or full-domain equality for
the pairs is required. -/
theorem ConvergesWithinOnCompacts.eventually_mem_actualTimes_of_tendsto
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (hconv : ConvergesWithinOnCompacts P C J)
    (hTimes : ∀ n, (P (some n)).times.OrdConnected)
    {x : ℝ} {xseq : ℕ → ℝ}
    (hx : x ∈ interior (I none))
    (hseq : Filter.Tendsto xseq Filter.atTop (nhds x)) :
    ∀ᶠ n in Filter.atTop, xseq n ∈ (P (some n)).times := by
  obtain ⟨a, b, _, hnhds, hwindow⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  have hxwindow : x ∈ Ioo a b := Icc_mem_nhds_iff.mp hnhds
  filter_upwards [(hconv a b hwindow).2.1,
    hseq.eventually (Ioo_mem_nhds hxwindow.1 hxwindow.2)] with n hn hxn
  have hactual {c d : ℝ} (hcd : c < d) (hcdI : Ioo c d ⊆ I (some n)) :
      ∃ y ∈ Ioo c d, y ∈ (P (some n)).times := by
    have hpos : volume (Ioo c d) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)).ne'
    have hae : ∀ᵐ y ∂volume, y ∉ I (some n) \ (P (some n)).times :=
      measure_eq_zero_iff_ae_notMem.mp (P (some n)).null_compl
    obtain ⟨y, hy, hybad⟩ :=
      ((frequently_ae_mem_iff.mpr hpos).and_eventually hae).exists
    refine ⟨y, hy, ?_⟩
    by_contra hnot
    exact hybad ⟨hcdI hy, hnot⟩
  obtain ⟨s, hs, hsactual⟩ := hactual hxn.1 (by
    intro y hy
    exact hn.1 ⟨hy.1.le, hy.2.le.trans hxn.2.le⟩)
  obtain ⟨t, ht, htactual⟩ := hactual hxn.2 (by
    intro y hy
    exact hn.1 ⟨hxn.1.le.trans hy.1.le, hy.2.le⟩)
  exact (hTimes n).out hsactual htactual ⟨hs.2.le, ht.1.le⟩

end Bamler.MetricFlowPair
