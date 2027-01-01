/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceIncreasingDomain
import RicciFlow.Bamler.MetricFlow.CorrespondenceAdjoinedConvergence
/-! # One actual adjoined limit converging for every retained stage -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
private abbrev increasingIndexedFlows {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)}
    {A : Set ℝ} (_C : Correspondence.{u, v} F A) := F


/-- Actual all-valid-tail probability and kernel-row limits, together with
summable adjacent comparisons retaining increasing J_n, give within-convergence
to the SAME adjoined limit uniformly over EVERY fixed J_k. -/
theorem tendsto_fDistanceWithin_adjoin_of_increasing_summable_comparisons
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A L : Set ℝ}
    (C : Correspondence.{u, u} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) (J n) (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞)
    (hLA : L ⊆ A) (hJL : (⋃ k, J k) ⊆ L) (hnull : volume (A \ L) = 0)
    (G : MetricFlow.{u} L) (ν : G.ConjugateHeatFlow)
    (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩) (he : ∀ t, Isometry (e t))
    (hfull : ∀ t, (ν.probability t : Measure (G.Slice t)).support = univ)
    (hp : ∀ (t : L) (N : ℕ) (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)),
      Tendsto (fun n => wassersteinOnePrimal
        (((μ (n + N)).probability ⟨t, C.subset_domain (n + N) (htN n)⟩).map
          (C.embedding (n + N) ⟨t, htN n⟩)) ((ν.probability t).map (e t))) atTop (𝓝 0))
    (hk : ∀ (s t : L) (hst : s ≤ t) (N : ℕ)
      (hsN : ∀ n, (s : ℝ) ∈ C.times (n + N))
      (htN : ∀ n, (t : ℝ) ∈ C.times (n + N)) (x : G.Slice t)
      (xn : ∀ n, (F (n + N)).Slice ⟨t, C.subset_domain (n + N) (htN n)⟩),
      Tendsto (fun n => C.embedding (n + N) ⟨t, htN n⟩ (xn n)) atTop (𝓝 (e t x)) →
      Tendsto (fun n => wassersteinOnePrimal
        (((F (n + N)).kernelProbability ⟨s, C.subset_domain (n + N) (hsN n)⟩
          ⟨t, C.subset_domain (n + N) (htN n)⟩ hst (xn n)).map
            (C.embedding (n + N) ⟨s, hsN n⟩))
        ((G.kernelProbability s t hst x).map (e s))) atTop (𝓝 0)) :
    ∀ k, Tendsto (fun n => (C.adjoinFlow hLA G e he).fDistanceWithin (some n) none (μ n) ν (J k))
      atTop (𝓝 0) := by
  classical
  intro k₀
  let B' (n : ℕ) := (B n).monoRetained (empty_subset (J n))
  let D := C.adjoinFlow hLA G e he
  let α : ∀ o, (increasingIndexedFlows D o).ConjugateHeatFlow := fun o => by
    cases o with | none => exact ν | some n => exact μ n
  let : ∀ t : A, CompleteSpace (D.Space t) := fun t => inferInstanceAs (CompleteSpace (C.Space t))
  let : ∀ t : A, SeparableSpace (D.Space t) := fun t => inferInstanceAs (SeparableSpace (C.Space t))
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨a, _, ha', haε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have ha : 0 < a := ENNReal.ofReal_pos.mp ha'
  have ha4 : 0 < a / 4 := div_pos ha (by norm_num)
  have hsmall := C.eventually_fDistanceWithin_tail_lt μ B' hr (ENNReal.ofReal_pos.mpr ha4)
  have hvol := (C.tendsto_volume_tail_exceptional_zero μ B' hr2).eventually_lt_const
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha))
  obtain ⟨N, ⟨hN, hNV⟩, hkN⟩ := ((hsmall.and hvol).and (eventually_ge_atTop k₀)).exists
  change volume (⋃ k ≥ N, (B k).exceptional) < ENNReal.ofReal (a ^ 2) at hNV
  let E : Set ℝ := (⋃ k ≥ N, (B k).exceptional) ∪ (A \ L)
  have hEA : E ⊆ A := by
    intro t ht
    rcases ht with ht | ht
    · obtain ⟨k, hk⟩ := mem_iUnion.mp ht
      obtain ⟨_, htk⟩ := mem_iUnion.mp hk
      exact (B k).exceptional_subset htk
    · exact ht.1
  have hE : NullMeasurableSet E volume :=
    ((NullMeasurableSet.iUnion fun k => NullMeasurableSet.iUnion fun _ =>
      (B k).measurable_exceptional)).union (NullMeasurableSet.of_null hnull)
  have hJE : J k₀ ⊆ A \ E := by
    intro t ht
    refine ⟨((B k₀).retained ht).1, ?_⟩
    rintro (htail | hnot)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp htail
      obtain ⟨hNk, htk⟩ := mem_iUnion.mp hk
      exact ((B k).retained (hJ (hkN.trans hNk) ht)).2 htk
    · exact hnot.2 (hJL (mem_iUnion.mpr ⟨k₀,ht⟩))
  have hEL : A \ E ⊆ L := by
    intro t ht
    by_contra hn
    exact ht.2 (Or.inr ⟨ht.1, hn⟩)
  have hgood : A \ E ⊆ A \ ⋃ k ≥ N, (B k).exceptional := by
    intro t ht
    exact ⟨ht.1, fun h => ht.2 (Or.inl h)⟩
  have htimes (k : ℕ) (hNk : N ≤ k) : A \ E ⊆ C.times k := by
    intro t ht
    exact ((B k).defined ⟨ht.1, fun h =>
      (hgood ht).2 (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hNk, h⟩⟩)⟩).1
  have hVE : volume E ≤ ENNReal.ofReal (a ^ 2) := by
    exact (measure_union_le _ _).trans (by simpa only [hnull, add_zero] using hNV.le)
  filter_upwards [eventually_ge_atTop N] with i hi
  have h3D : 3 * ENNReal.ofReal (a / 4) ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hD : ∀ᶠ n in atTop, D.fDistanceWithin (some i) (some (n + N))
      (α (some i)) (α (some (n + N))) (A \ E) ≤ ENNReal.ofReal (a / 4) := by
    apply Eventually.of_forall
    intro n
    have hb := (fDistanceWithin_mono_retained hgood).trans
      (hN i hi (n + N) (Nat.le_add_left N n)).le
    have heq := D.fDistanceWithin_reindex Option.some (a := i) (b := n + N)
      (μ := μ i) (ν := μ (n + N)) (J := A \ E)
    exact heq.symm.trans_le hb
  obtain ⟨Q, _⟩ := D.exists_comparison_of_probability_and_row_limits
    (fun n => some (n + N)) (some i) none α E hE hEA hJE a ha hVE
    (htimes i hi) hEL (fun n => htimes (n + N) (Nat.le_add_left N n))
    (fun t => hfull ⟨t, hEL t.property⟩)
    (fun t => hp ⟨t, hEL t.property⟩ N (fun n => htimes (n + N) (Nat.le_add_left N n) t.property))
    (fun s t hst y xn hxn => hk ⟨s, hEL s.property⟩ ⟨t, hEL t.property⟩ hst N
      (fun n => htimes (n + N) (Nat.le_add_left N n) s.property)
      (fun n => htimes (n + N) (Nat.le_add_left N n) t.property) y xn hxn)
    (ENNReal.ofReal (a / 4)) h3D hD
  exact ((fDistanceWithin_le_of_comparison Q).trans_lt haε).le
end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow.Correspondence
universe u
/-- Construct ONE actual conull full-support flow containing the union of
increasing retained sets, its isometries into the SAME original ambient slices,
and within-convergence of the entire original sequence for EVERY fixed stage.
No limiting flow, kernels, probabilities or compatibility data are assumed. -/
theorem exists_conull_limit_within_of_increasing_summable_comparisons
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, u} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (J : ℕ → Set ℝ) (hJ : Monotone J)
    {r : ℕ → ℝ}
    (B : ∀ n, C.AdmissibleComparison n (n + 1) (μ n) (μ (n + 1)) (J n) (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞)
    (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ (L : Set ℝ) (hLA : L ⊆ A), (⋃ n, J n) ⊆ L ∧ volume (A \ L) = 0 ∧
      ∃ (G : MetricFlow.{u} L) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩) (he : ∀ t, Isometry (e t)),
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      ∀ k, Tendsto (fun n => (C.adjoinFlow hLA G e he).fDistanceWithin (some n) none (μ n) ν (J k))
        atTop (𝓝 0) := by
  obtain ⟨L, hLA, hJL, hnull, _, G, ν, e, he, hfull, hp, hk⟩ :=
    C.exists_conull_limit_flow_of_increasing_summable_comparisons μ J hJ B hr hr2
  exact ⟨L, hLA, hJL, hnull, G, ν, e, he, hfull,
    C.tendsto_fDistanceWithin_adjoin_of_increasing_summable_comparisons μ J hJ B hr hr2
      hLA hJL hnull G ν e he hfull hp hk⟩
end Bamler.MetricFlow.Correspondence
