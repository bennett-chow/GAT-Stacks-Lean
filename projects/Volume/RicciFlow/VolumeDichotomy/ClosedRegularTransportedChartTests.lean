/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularCompactChartValues

/-! # Zero extension of the physical chart tests on compact parts of other charts

A chart need not contain the other compact set. Compatible weights or
weighted inverse coordinates with compact support may be pushed through
their actual row chart and extended by zero. The result converges
uniformly on the other compact set, including across the boundary of
the first chart image.
-/

noncomputable section
open Set Filter Function TopologicalSpace
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Uniform convergence of a compactly supported observable from D along
the original maps of B. The limiting value f is zero wherever a point
of B has no representative in D. -/
theorem closedRegularSlice_zero_extended_chart_test_tendsto
    {H : ℝ≥0} (setting : Setting P C J H) (B D : ConvergenceChart P C J)
    {t : ℝ} (ht : t ∈ interior B.lim.times) (hs : t ∈ interior D.lim.times)
    {S : Set B.lim.Carrier} (hS : IsCompact S)
    {Z : Type*} [NormedAddCommGroup Z] (f : B.lim.Carrier → Z) (g : D.lim.Carrier → Z)
    (hf : Continuous f) (hg : Continuous g) (compact : HasCompactSupport g)
    (agree : ∀ p ∈ S, ∀ q, B.lim.toSpaceTime (p, ⟨t, interior_subset ht⟩) =
      D.lim.toSpaceTime (q, ⟨t, interior_subset hs⟩) → f p = g q)
    (cover : ∀ p ∈ S, f p ≠ 0 → ∃ q, B.lim.toSpaceTime (p, ⟨t, interior_subset ht⟩) =
      D.lim.toSpaceTime (q, ⟨t, interior_subset hs⟩)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ (ha : t ∈ (B.chart k).times) (hb : t ∈ (D.chart k).times),
      let d (q : D.lim.Carrier) := (D.chart k).toSpaceTime (D.toCarrier k q, ⟨t, hb⟩)
      ∀ p ∈ S, dist (f p) (Function.extend d g 0
        ((B.chart k).toSpaceTime (B.toCarrier k p, ⟨t, ha⟩))) < ε := by
  classical
  let T := S ∩ {p | ε ≤ dist (f p) 0}
  have hT : IsCompact T := hS.inter_right (isClosed_le continuous_const (hf.dist continuous_const))
  have hit := closedRegularSlice_eventually_compact_inverse_overlap B D t
    (interior_subset ht) (interior_subset hs) T hT ⊤ f g hf.continuousOn hg.continuousOn (by
      intro p hp
      have high : ε ≤ dist (f p) 0 := hp.2
      have hne : f p ≠ 0 := fun h => hε.not_ge (by simpa only [h, dist_self] using high)
      obtain ⟨q, hq⟩ := cover p hp.1 hne
      exact ⟨q, mem_univ _, hq, agree p hp.1 q hq⟩) ε hε
  have matched := closedRegularSlice_eventually_close_at_common_chart_points setting B D ht hs
    hS compact f g hf.continuousOn hg.continuousOn (fun p hp q _ => agree p hp q) ε hε
  filter_upwards [B.eventually_embedding, D.eventually_embedding, matched, hit] with k hb hd hm hh
  let ha := hb.1 (interior_subset ht)
  let hc := hd.1 (interior_subset hs)
  let d (q : D.lim.Carrier) := (D.chart k).toSpaceTime (D.toCarrier k q, ⟨t, hc⟩)
  have inj : Injective d := fun _ _ eq => hd.2.1
    (congrArg Prod.fst ((D.chart k).isOpenEmbedding_toSpaceTime.injective eq))
  refine ⟨ha, hc, ?_⟩
  intro _ p hp
  let x := (B.chart k).toSpaceTime (B.toCarrier k p, ⟨t, ha⟩)
  change dist (f p) (extend d g 0 x) < ε
  by_cases high : ε ≤ dist (f p) 0
  · obtain ⟨q, _, _, _, hq, near⟩ := hh p ⟨hp, high⟩
    have eq : x = d q := hq
    rwa [eq, inj.extend_apply]
  have small := lt_of_not_ge high
  by_cases inside : ∃ q, d q = x
  · obtain ⟨q, eq⟩ := inside
    rw [← eq, inj.extend_apply]
    by_cases active : g q = 0
    · rwa [active]
    exact hm ha hc p hp q (subset_tsupport g (mem_support.mpr active)) eq.symm
  · rw [Function.extend_apply' (f := d) g (0 : (P (some k)).flow.SpaceTime → Z) x inside]
    exact small

end RicciFlow.VolumeDichotomy
