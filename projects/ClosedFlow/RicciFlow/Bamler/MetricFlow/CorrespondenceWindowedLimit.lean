/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairVaryingIncreasingLimit
import RicciFlow.Bamler.MetricFlow.CorrespondenceIncreasingConvergence
/-! # Windowed summable comparisons: one actual limit flow over an ambient of infinite measure

The windowed analogue (W-1) of main's increasing engine
`exists_conull_limit_within_of_increasing_summable_comparisons`. Adjacent comparisons are given
only on the windows `A ∩ W n` of an increasing family of measurable windows covering the
ambient `A`, with summable radii, so `A` may have infinite measure (an unbounded past).

* `tendsto_fDistanceWithin_adjoin_of_windowed_summable_comparisons` (W-1b): for every window
  `k`, within-correspondence convergence on `J k` of the ENTIRE original sequence to the SAME
  adjoined limit, in the correspondence restricted to the window `A ∩ W k`. It is a per-window
  copy of the proof of main's
  `tendsto_fDistanceWithin_adjoin_of_increasing_summable_comparisons`.
* `exists_limit_flow_of_windowed_summable_comparisons` (W-1): the conull actual limit flow of
  `exists_conull_limit_flow_of_windowed_summable_comparisons` (W-1a) together with W-1b.

No limiting flow, kernel, probability or compatibility datum is assumed.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w

/-- The indexed family of flows of a correspondence. A private replica of the private
abbreviation `increasingIndexedFlows` of
`RicciFlow.Bamler.MetricFlow.CorrespondenceIncreasingConvergence`, which is not accessible
here; it only names the type of the conjugate heat flows of an adjoined correspondence. -/
private abbrev windowedIndexedFlows {ι : Type w} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ} (_C : Correspondence.{u, v} F A) := F

/-- **Windowed within-convergence to the adjoined limit (W-1b).** Actual all-valid-tail
probability and kernel-row limits to a conull full-support flow `G`, together with summable
adjacent comparisons given only on the increasing measurable windows `A ∩ W n` and retaining
increasing `J n`, give within-convergence of the ENTIRE original sequence to the SAME adjoined
limit, uniformly on `J k`, in the correspondence restricted to EACH window `A ∩ W k`.

Source: a per-window copy of the proof of
`tendsto_fDistanceWithin_adjoin_of_increasing_summable_comparisons`
(`CorrespondenceIncreasingConvergence`). Exactly what changed:
* the comparisons `B n` live in `C.restrictTime (A ∩ W n ⊆ A)` instead of in `C`, and
  `hAm`, `W`, `hW`, `hWm` are added;
* the conclusion is in `(C.adjoinFlow hLA G e he).restrictTime (A ∩ W k ⊆ A)` instead of in
  `C.adjoinFlow hLA G e he`;
* in the proof, for the window `k` the tail comparisons are
  `(B (k + m)).toNestedRestriction`, moved to the window `A ∩ W k`, with empty retained set and
  reindexed by `(k + ·)`; the exceptional set is the union of their tail exceptional sets with
  `(A ∩ W k) \ L`; `exists_comparison_of_probability_and_row_limits` is applied in the window
  with original indices `some (n + (k + N))`, and the index identity
  `k + (n + N) = n + (k + N)` is transported inside `fDistanceWithin`. -/
theorem tendsto_fDistanceWithin_adjoin_of_windowed_summable_comparisons
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A L : Set ℝ}
    (C : Correspondence.{u, u} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hAm : MeasurableSet A)
    (W : ℕ → Set ℝ) (hW : Monotone W) (hWm : ∀ n, MeasurableSet (W n))
    (J : ℕ → Set ℝ) (hJ : Monotone J) {r : ℕ → ℝ}
    (B : ∀ n, (C.restrictTime (inter_subset_left : A ∩ W n ⊆ A)).AdmissibleComparison
      n (n + 1) (μ n) (μ (n + 1)) (J n) (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞) (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞)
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
    ∀ k, Tendsto (fun n => ((C.adjoinFlow hLA G e he).restrictTime
      (inter_subset_left : A ∩ W k ⊆ A)).fDistanceWithin (some n) none (μ n) ν (J k))
      atTop (𝓝 0) := by
  classical
  intro k
  have hA'A : A ∩ W k ⊆ A := inter_subset_left
  have hA'm : NullMeasurableSet (A ∩ W k) volume := (hAm.inter (hWm k)).nullMeasurableSet
  let D := C.adjoinFlow hLA G e he
  let X := D.restrictTime hA'A
  let α : ∀ o, (windowedIndexedFlows D o).ConjugateHeatFlow := fun o => by
    cases o with | none => exact ν | some n => exact μ n
  let : ∀ t : (A ∩ W k : Set ℝ), CompleteSpace (X.Space t) :=
    fun t => inferInstanceAs (CompleteSpace (C.Space ⟨t, hA'A t.property⟩))
  let : ∀ t : (A ∩ W k : Set ℝ), SeparableSpace (X.Space t) :=
    fun t => inferInstanceAs (SeparableSpace (C.Space ⟨t, hA'A t.property⟩))
  have hsub (m : ℕ) : A ∩ W k ⊆ A ∩ W (k + m) :=
    fun x hx => ⟨hx.1, hW (Nat.le_add_right k m) hx.2⟩
  let Y := (C.restrictTime hA'A).reindex (fun m => k + m)
  let B₁ (m : ℕ) : Y.AdmissibleComparison m (m + 1) (μ (k + m)) (μ (k + m + 1)) ∅
      (r (k + m)) :=
    AdmissibleComparison.reindex (fun m => k + m)
      (((B (k + m)).toNestedRestriction inter_subset_left hA'A (hsub m) hA'm).monoRetained
        (empty_subset _))
  have hr' : (∑' m, ENNReal.ofReal (r (k + m))) ≠ ∞ :=
    ne_top_of_le_ne_top hr (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective k)
      (fun n => ENNReal.ofReal (r n)))
  have hr2' : (∑' m, ENNReal.ofReal (r (k + m) ^ 2)) ≠ ∞ :=
    ne_top_of_le_ne_top hr2 (ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective k)
      (fun n => ENNReal.ofReal (r n ^ 2)))
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨a, _, ha', haε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have ha : 0 < a := ENNReal.ofReal_pos.mp ha'
  have ha4 : 0 < a / 4 := div_pos ha (by norm_num)
  have hsmall := Y.eventually_fDistanceWithin_tail_lt (fun m => μ (k + m)) B₁ hr'
    (ENNReal.ofReal_pos.mpr ha4)
  have hvol := (Y.tendsto_volume_tail_exceptional_zero (fun m => μ (k + m)) B₁
    hr2').eventually_lt_const (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha))
  obtain ⟨N, hN, hNV⟩ := (hsmall.and hvol).exists
  change volume (⋃ m ≥ N, (B₁ m).exceptional) < ENNReal.ofReal (a ^ 2) at hNV
  let E : Set ℝ := (⋃ m ≥ N, (B₁ m).exceptional) ∪ ((A ∩ W k) \ L)
  have hnull' : volume ((A ∩ W k) \ L) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left hA'A) hnull
  have hEA : E ⊆ A ∩ W k := by
    intro t ht
    rcases ht with ht | ht
    · obtain ⟨m, hm⟩ := mem_iUnion.mp ht
      obtain ⟨_, htm⟩ := mem_iUnion.mp hm
      exact (B₁ m).exceptional_subset htm
    · exact ht.1
  have hE : NullMeasurableSet E volume :=
    ((NullMeasurableSet.iUnion fun m => NullMeasurableSet.iUnion fun _ =>
      (B₁ m).measurable_exceptional)).union (NullMeasurableSet.of_null hnull')
  have hJE : J k ⊆ (A ∩ W k) \ E := by
    intro t ht
    refine ⟨((B k).retained ht).1, ?_⟩
    rintro (htail | hnot)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp htail
      obtain ⟨_, htm⟩ := mem_iUnion.mp hm
      exact ((B (k + m)).retained (hJ (Nat.le_add_right k m) ht)).2 htm.1
    · exact hnot.2 (hJL (mem_iUnion.mpr ⟨k, ht⟩))
  have hEL : (A ∩ W k) \ E ⊆ L := by
    intro t ht
    by_contra hn
    exact ht.2 (Or.inr ⟨ht.1, hn⟩)
  have hgood : (A ∩ W k) \ E ⊆ (A ∩ W k) \ ⋃ m ≥ N, (B₁ m).exceptional := by
    intro t ht
    exact ⟨ht.1, fun h => ht.2 (Or.inl h)⟩
  have htimes (j : ℕ) (hj : k + N ≤ j) : (A ∩ W k) \ E ⊆ X.times (some j) := by
    obtain ⟨m, rfl⟩ : ∃ m, j = k + m := ⟨j - k, by omega⟩
    intro t ht
    exact ((B₁ m).defined ⟨ht.1, fun h =>
      (hgood ht).2 (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨by omega, h⟩⟩)⟩).1
  have hnone : (A ∩ W k) \ E ⊆ X.times none := fun t ht => ⟨hEL ht, ht.1⟩
  have hVE : volume E ≤ ENNReal.ofReal (a ^ 2) := by
    exact (measure_union_le _ _).trans (by simpa only [hnull', add_zero] using hNV.le)
  filter_upwards [eventually_ge_atTop (k + N)] with i hi
  obtain ⟨m, rfl⟩ : ∃ m, i = k + m := ⟨i - k, by omega⟩
  have hm : N ≤ m := by omega
  have h3D : 3 * ENNReal.ofReal (a / 4) ≤ ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hidx : ∀ a b : ℕ, a = b →
      X.fDistanceWithin (some (k + m)) (some a) (α (some (k + m))) (α (some a))
        ((A ∩ W k) \ E) =
      X.fDistanceWithin (some (k + m)) (some b) (α (some (k + m))) (α (some b))
        ((A ∩ W k) \ E) := by
    rintro a b rfl
    rfl
  have hD : ∀ᶠ n in atTop, X.fDistanceWithin (some (k + m)) (some (n + (k + N)))
      (α (some (k + m))) (α (some (n + (k + N))))
      ((A ∩ W k) \ E) ≤ ENNReal.ofReal (a / 4) := by
    apply Eventually.of_forall
    intro n
    have hb := (fDistanceWithin_mono_retained hgood).trans
      (hN m hm (n + N) (Nat.le_add_left N n)).le
    have heq := X.fDistanceWithin_reindex (fun j => some (k + j)) (a := m) (b := n + N)
      (μ := μ (k + m)) (ν := μ (k + (n + N))) (J := (A ∩ W k) \ E)
    exact ((hidx _ _ (by omega : k + (n + N) = n + (k + N))).symm.trans heq.symm).trans_le hb
  obtain ⟨Q, _⟩ := X.exists_comparison_of_probability_and_row_limits
    (fun n => some (n + (k + N))) (some (k + m)) none α E hE hEA hJE a ha hVE
    (htimes (k + m) hi) hnone (fun n => htimes (n + (k + N)) (Nat.le_add_left _ n))
    (fun t => hfull ⟨t, hEL t.property⟩)
    (fun t => hp ⟨t, hEL t.property⟩ (k + N)
      (fun n => (htimes (n + (k + N)) (Nat.le_add_left _ n) t.property).1))
    (fun s t hst y xn hxn => hk ⟨s, hEL s.property⟩ ⟨t, hEL t.property⟩ hst (k + N)
      (fun n => (htimes (n + (k + N)) (Nat.le_add_left _ n) s.property).1)
      (fun n => (htimes (n + (k + N)) (Nat.le_add_left _ n) t.property).1) y xn hxn)
    (ENNReal.ofReal (a / 4)) h3D hD
  exact ((fDistanceWithin_le_of_comparison Q).trans_lt haε).le

/-- **One actual limit flow from windowed summable comparisons (W-1).** Adjacent comparisons
are given only on the windows `A ∩ W n` of an increasing family of measurable windows covering
the measurable ambient `A`, with summable radii and squared radii, retaining increasing `J n`;
`A` may have infinite measure. There are a conull actual time set `L ⊆ A` containing every
`J n`, ONE actual flow `G` over `L` with a full-support conjugate heat flow `ν`, actual
isometric embeddings of its slices into the SAME original ambient slices, and, for EVERY window
`k`, within-convergence on `J k` of the ENTIRE original sequence to `(G, ν)` in the adjoined
correspondence restricted to the window `A ∩ W k`.

Proof: `exists_conull_limit_flow_of_windowed_summable_comparisons` (W-1a) gives `L`, `G`, `ν`,
the embeddings and the tail limits, and
`tendsto_fDistanceWithin_adjoin_of_windowed_summable_comparisons` (W-1b) gives the
within-convergence on every window. -/
theorem exists_limit_flow_of_windowed_summable_comparisons
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ}
    (C : Correspondence.{u, u} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)] [∀ t : A, SeparableSpace (C.Space t)]
    (hAm : MeasurableSet A)
    (W : ℕ → Set ℝ) (hW : Monotone W) (hWm : ∀ n, MeasurableSet (W n))
    (hcover : A ⊆ ⋃ n, W n) (J : ℕ → Set ℝ) (hJ : Monotone J) {r : ℕ → ℝ}
    (B : ∀ n, (C.restrictTime (inter_subset_left : A ∩ W n ⊆ A)).AdmissibleComparison
      n (n + 1) (μ n) (μ (n + 1)) (J n) (r n))
    (hr : (∑' n, ENNReal.ofReal (r n)) ≠ ∞) (hr2 : (∑' n, ENNReal.ofReal (r n ^ 2)) ≠ ∞) :
    ∃ (L : Set ℝ) (hLA : L ⊆ A), (⋃ n, J n) ⊆ L ∧ volume (A \ L) = 0 ∧
      ∃ (G : MetricFlow.{u} L) (ν : G.ConjugateHeatFlow)
        (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩) (he : ∀ t, Isometry (e t)),
        (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
        ∀ k, Tendsto (fun n => ((C.adjoinFlow hLA G e he).restrictTime
          (inter_subset_left : A ∩ W k ⊆ A)).fDistanceWithin (some n) none (μ n) ν (J k))
          atTop (𝓝 0) := by
  obtain ⟨L, hLA, hJL, hnull, -, G, ν, e, he, hfull, hp, hk⟩ :=
    C.exists_conull_limit_flow_of_windowed_summable_comparisons μ hAm W hW hWm hcover J hJ B
      hr hr2
  exact ⟨L, hLA, hJL, hnull, G, ν, e, he, hfull,
    C.tendsto_fDistanceWithin_adjoin_of_windowed_summable_comparisons μ hAm W hW hWm J hJ B
      hr hr2 hLA hJL hnull G ν e he hfull hp hk⟩

end Bamler.MetricFlow.Correspondence
