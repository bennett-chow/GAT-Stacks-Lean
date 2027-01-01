/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceConcentrationLimit
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequence
import RicciFlow.Bamler.MetricFlow.PairConullRestriction
/-! # Concentrated representatives of actual within-limits -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}
/-- Whole-domain convergence and concentrated source flows preserve the kernel
variance bound at every ordered pair of retained times. Source embeddings are
only eventually present; supported approximating terminal points are constructed. -/
theorem ConvergesWithin.kernel_variance_le
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithin P C J) {H : NNReal}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H)
    (s t : (P none).times) (hs : (s : ℝ) ∈ J) (ht : (t : ℝ) ∈ J)
    (hst : s ≤ t) (x y : (P none).flow.Slice t) :
    metricVariance ((P none).flow.kernel s t hst x) ((P none).flow.kernel s t hst y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h.2.1
  have hsN n := hN (n + N) (Nat.le_add_left N n) hs
  have htN n := hN (n + N) (Nat.le_add_left N n) ht
  let sA : A := ⟨s, C.subset_ambient none (hsN 0).2⟩
  let tA : A := ⟨t, C.subset_ambient none (htN 0).2⟩
  have hd : Tendsto (fun n => C.fDistanceWithin (some (n + N)) none
      (P (some (n + N))).conjugate (P none).conjugate J) atTop (𝓝 0) :=
    h.2.2.comp (tendsto_add_atTop_nat N)
  have hx : x ∈ ((P none).conjugate.probability t : Measure _).support := by
    rw [(P none).fullSupport]
    trivial
  have hy : y ∈ ((P none).conjugate.probability t : Measure _).support := by
    rw [(P none).fullSupport]
    trivial
  exact C.kernel_variance_le_of_tendsto_within (fun o => (P o).conjugate)
    (fun n => some (n + N)) none sA tA (fun n => (hsN n).1) (fun n => (htN n).1)
    (hsN 0).2 (htN 0).2 hst hs ht hd (fun n => hH (n + N)) x y hx hy

/-- The target's actual restriction to retained times is H-concentrated. -/
theorem ConvergesWithin.isHConcentrated_restrict
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithin P C J) {H : NNReal}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H) (hJ : J ⊆ (P none).times) :
    ((P none).flow.restrict hJ).IsHConcentrated H := by
  intro s t hst x y
  exact h.kernel_variance_le hH ⟨s, hJ s.2⟩ ⟨t, hJ t.2⟩ s.2 t.2 hst x y

/-- Concentration survives on an ACTUAL conull time restriction of the given
limit, retaining every designated time. The original limit's exceptional-time
kernels are not assumed concentrated. -/
theorem ConvergesWithin.exists_conull_isHConcentrated
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithin P C J) {H : NNReal}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H) :
    ∃ G : Set ℝ, ∃ hG : G ⊆ (P none).times,
      volume (I none \ G) = 0 ∧ J ⊆ G ∧ ((P none).flow.restrict hG).IsHConcentrated H := by
  obtain ⟨κ, _, E, hanti, hE, _, hnull, _, hconv, _⟩ := h.exists_subsequence_timewise
  let : ∀ t, SeparableSpace ((C.reindex (Option.map κ)).Space t) :=
    fun t => inferInstanceAs (SeparableSpace (C.Space t))
  let G := I none \ ⋂ N, E N
  have hGtimes : G ⊆ (P none).times := by
    intro t ht
    obtain ⟨N, hN⟩ : ∃ N, t ∉ E N := by simpa only [mem_iInter, not_forall] using ht.2
    obtain ⟨n, hn⟩ := (hconv N).2.1.exists
    exact C.subset_domain none (hn ⟨ht.1, hN⟩).2
  refine ⟨G, hGtimes, ?_, ?_, ?_⟩
  · apply measure_mono_null (t := ⋂ N, E N) _ hnull
    intro t ht
    by_contra hnot
    exact ht.2 ⟨ht.1, hnot⟩
  · intro t ht
    exact ⟨((hE 0).2 ht).1, fun hbad => ((hE 0).2 ht).2 (mem_iInter.mp hbad 0)⟩
  · intro s t hst x y
    obtain ⟨M, hM⟩ : ∃ M, (s : ℝ) ∉ E M := by
      simpa only [mem_iInter, not_forall] using s.2.2
    obtain ⟨N, hN⟩ : ∃ N, (t : ℝ) ∉ E N := by
      simpa only [mem_iInter, not_forall] using t.2.2
    have hs : (s : ℝ) ∈ I none \ E (max M N) :=
      ⟨s.2.1, fun hb => hM (hanti (le_max_left M N) hb)⟩
    have ht : (t : ℝ) ∈ I none \ E (max M N) :=
      ⟨t.2.1, fun hb => hN (hanti (le_max_right M N) hb)⟩
    exact (hconv (max M N)).kernel_variance_le (fun n => hH (κ n))
      ⟨s, hGtimes s.2⟩ ⟨t, hGtimes t.2⟩ hs ht hst x y
end Bamler.MetricFlowPair
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}
/-- An actual within-limit of H-concentrated pairs has an H-concentrated
representative over the SAME ambient domain, with an actual J-retaining
almost-always flow isometry preserving all distinguished probabilities. -/
theorem ConvergesWithin.exists_isHConcentrated_aeIsometry
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithin P C J) {H : NNReal}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H) :
    ∃ Q : MetricFlowPair.{u} (I none), Q.IsFullyDefinedOn J ∧
      Q.flow.IsHConcentrated H ∧ ∃ e : AEIsometry (P none) Q, e.IsFullyDefinedOn J := by
  obtain ⟨G, hG, hnull, hJ, hconc⟩ := h.exists_conull_isHConcentrated hH
  exact ⟨(P none).conullRestrict hG hnull, hJ, hconc,
    (P none).conullRestrictIsometry hG hnull, hJ⟩
end Bamler.MetricFlowPair
