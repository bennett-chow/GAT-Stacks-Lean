/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairWindowedCauchyLimit
import RicciFlow.Bamler.MetricFlow.PairFutureContinuousLimit
import RicciFlow.Bamler.MetricFlow.PairCompactMeanDistance
import RicciFlow.Bamler.MetricFlow.PairMeanSelection
import RicciFlow.Bamler.MetricFlow.PairMeanDistanceConvergence
import RicciFlow.Bamler.MetricFlow.PairProbabilityStability
import RicciFlow.Bamler.MetricFlow.PairConcentrationStability
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.PairConullRestriction
import RicciFlow.MeasureTheory.Measure.CompactContinuityExhaustion
import RicciFlow.Order.Filter.DiagonalPairwise
import RicciFlow.Bamler.MetricFlow.PairRestrictedTimeContinuity
/-! # The varying conull producer for Theorem 7.7 over varying intervals (W-3)

Journal Theorem 7.7 over varying intervals (Inventiones 2023, p. 1225; standing assumptions
p. 1224; arXiv label `Thm_compactness_CF_conv_timewise`, l. 4252-4262 of the pinned TeX, proof
l. 4615-4700), windowed route, step W-3. The ORIGINAL pairs are fully defined over intervals
`I^i ⊆ (-∞, t_max]` converging to `I^∞` by pointwise eventual membership, with the class split
written as `F^{I^∞ ∩ {t_max}}_{I^i}(H, V, b, r)` (see `PairVaryingIncreasingLimit`). The cases
open after `exists_timewise_limit_of_varying_intervals_of_bddBelow_of_common_top` are covered:
an UNBOUNDED past (infinite measure) and a non-attained top with `sup I^i < t_max`. The main
result `exists_varying_conull_subsequence_limit_with_mean` is the varying, windowed analogue of
main's `exists_conull_subsequence_limit_with_mean_of_full_bounds`.

Contents:

* `Filter.tendsto_pointwise_of_dense_of_eventually_order_modulus`,
  `Real.exists_subseq_tendsto_of_eventually_sqrt_modulus`: copies of main's pointwise selection
  lemmas with the modulus holding only EVENTUALLY (the original means over varying intervals
  satisfy it only once both times are original times);
* `ConvergesWithinOnCompacts.transportLimit` (with
  `fDistanceWithin_restrictTime_transportLimit_le`): the compact-interval analogue of P-H's
  `ConvergesWithin.transportLimit`;
* `ConvergesWithinOnCompacts.kernel_variance_le`, `.isHConcentrated`, `.variance_le`,
  `.hasVarianceMassBounds`, `.tendsto_meanDistanceAt`: compact-interval analogues of main's
  stability lemmas for Definition 6.1, through the windows `[s, t]` and `{t}`, with only eventual
  source hypotheses;
* `MeasureTheory.exists_compact_continuity_stages_of_window_exhaustion`: compact continuity
  stages along a window exhaustion of a possibly infinite-measure interval;
* `eventually_variance_le_of_varying`, `exists_subseq_tendsto_meanDistanceAt_of_varying` (journal
  Lemma 7.12, first assertion, over varying intervals) and
  `exists_eventually_Icc_window_compactnessBounds`;
* `exists_subsequence_windowed_cauchy_of_compact_continuity_stages`: journal Lemma 7.12 on
  windows, giving exactly the windowed Cauchy hypothesis of W-2;
* `exists_varying_conull_subsequence_limit_with_mean` (W-3).

Honest boundary. The limit is defined exactly on the conull union `⋃ k, K k` of the stages; the
filling of the remaining null set of times and one correspondence embedding all of `I^∞` are
W-4 (`PairVaryingAllTimeLimit`). Convergence at arbitrary times and on arbitrary compact
continuity sets is NOT asserted here.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Filter

/-- On an interval, a one-sided modulus holding only EVENTUALLY along the sequence, for each
ordered pair of points, upgrades convergence on a dense set containing retained endpoints and
every discontinuity of the target to convergence at every point.

Source: a copy of `Filter.tendsto_pointwise_of_dense_of_order_modulus`
(`RicciFlow.Analysis.Order.DensePointwiseConvergence`). Exactly what changed: the modulus
hypothesis `hmod` holds for each ordered pair `s ≤ t` only eventually in `n` instead of for every
`n`; in the proof the modulus at the two chosen comparison points is added to the two
`filter_upwards` steps. -/
theorem tendsto_pointwise_of_dense_of_eventually_order_modulus
    {I : Set ℝ} [OrdConnected I] (f : ℕ → I → ℝ) (D : I → ℝ)
    (ω : ℝ → ℝ) (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ s t : I, s ≤ t → ∀ᶠ n in atTop, f n s ≤ f n t + ω ((t : ℝ) - s))
    {S : Set I} (hdense : Dense S)
    (hbot : ∀ t : I, IsBot t → t ∈ S) (htop : ∀ t : I, IsTop t → t ∈ S)
    (hdisc : ∀ t : I, ¬ ContinuousAt D t → t ∈ S)
    (hlim : ∀ t ∈ S, Tendsto (fun n => f n t) atTop (𝓝 (D t))) :
    ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (D t)) := by
  intro t
  by_cases ht : t ∈ S
  · exact hlim t ht
  have hc : ContinuousAt D t := by
    by_contra h
    exact ht (hdisc t h)
  have hnb : ¬ IsBot t := fun h => ht (hbot t h)
  have hnt : ¬ IsTop t := fun h => ht (htop t h)
  obtain ⟨a, ha⟩ : ∃ a : I, a < t := by
    simpa only [IsBot, not_forall, not_le] using hnb
  obtain ⟨b, hb⟩ : ∃ b : I, t < b := by
    simpa only [IsTop, not_forall, not_le] using hnt
  obtain ⟨u, _, hu, hut⟩ := hdense.exists_seq_strictMono_tendsto_of_lt ha
  obtain ⟨v, _, hv, hvt⟩ := hdense.exists_seq_strictAnti_tendsto_of_lt hb
  have huval := continuous_subtype_val.tendsto t |>.comp hut
  have hvval := continuous_subtype_val.tendsto t |>.comp hvt
  have hwu : Tendsto (fun j => ω ((t : ℝ) - u j)) atTop (𝓝 0) := by
    have hz : Tendsto (fun j => (t : ℝ) - u j) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using (tendsto_const_nhds (x := (t : ℝ))).sub huval
    simpa only [Function.comp_def, hω0] using hω.tendsto.comp hz
  have hwv : Tendsto (fun j => ω ((v j : ℝ) - t)) atTop (𝓝 0) := by
    have hz : Tendsto (fun j => (v j : ℝ) - t) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using hvval.sub (tendsto_const_nhds (x := (t : ℝ)))
    simpa only [Function.comp_def, hω0] using hω.tendsto.comp hz
  have hlo : Tendsto (fun j => D (u j) - ω ((t : ℝ) - u j)) atTop (𝓝 (D t)) := by
    simpa only [Function.comp_def, sub_zero] using (hc.tendsto.comp hut).sub hwu
  have hup : Tendsto (fun j => D (v j) + ω ((v j : ℝ) - t)) atTop (𝓝 (D t)) := by
    simpa only [Function.comp_def, add_zero] using (hc.tendsto.comp hvt).add hwv
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨j, hj⟩ := ((tendsto_order.mp hlo).1 x hx).exists
    have hlj := (hlim (u j) (hu j).2).sub_const (ω ((t : ℝ) - u j))
    filter_upwards [(tendsto_order.mp hlj).1 x hj, hmod (u j) t (hu j).1.2.le] with n hn hm
    linarith
  · intro x hx
    obtain ⟨j, hj⟩ := ((tendsto_order.mp hup).2 x hx).exists
    have hlj := (hlim (v j) (hv j).2).add_const (ω ((v j : ℝ) - t))
    filter_upwards [(tendsto_order.mp hlj).2 x hj, hmod t (v j) (hv j).1.1.le] with n hn hm
    exact hm.trans_lt hn

end Filter

namespace Real

/-- Pointwise bounded functions on an interval sharing a one-sided square-root modulus that
holds only EVENTUALLY along the sequence (for each ordered pair of points) have one strictly
increasing subsequence converging at EVERY point. The limit has the modulus exactly and
countably many discontinuities.

Source: a copy of `Real.exists_subseq_tendsto_of_sqrt_modulus`
(`RicciFlow.Analysis.Order.SqrtModulusSelection`). Exactly what changed: the modulus hypothesis
`hmod` holds for each ordered pair `s ≤ t` only eventually in `n` instead of for every `n`; in
the proof the closed modulus condition is passed to the cluster point from this eventual
hypothesis, and the final upgrade uses
`Filter.tendsto_pointwise_of_dense_of_eventually_order_modulus` along the subsequence. -/
theorem exists_subseq_tendsto_of_eventually_sqrt_modulus
    {I : Set ℝ} (hI : OrdConnected I) (f : ℕ → I → ℝ)
    (hbounded : ∀ t, Bornology.IsBounded (range fun n => f n t))
    {H : ℝ} (hH : 0 ≤ H)
    (hmod : ∀ s t : I, s ≤ t → ∀ᶠ n in atTop, f n s ≤ f n t + Real.sqrt (H * ((t : ℝ) - s))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t, Tendsto (fun n => f (φ n) t) atTop (𝓝 (D t))) ∧
      (∀ s t : I, s ≤ t → D s ≤ D t + Real.sqrt (H * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable := by
  classical
  let : OrdConnected I := hI
  have hcompact := isCompact_pi_infinite (fun t : I => (hbounded t).isCompact_closure)
  obtain ⟨D, _, hcluster⟩ := hcompact.exists_mapClusterPt (u := f) (f := atTop)
    (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr
      (Filter.Eventually.of_forall (fun n t => subset_closure (mem_range_self n)))))
  have hDmod (s t : I) (hst : s ≤ t) :
      D s ≤ D t + Real.sqrt (H * ((t : ℝ) - s)) := by
    have hclosed : IsClosed {g : I → ℝ | g s ≤ g t + Real.sqrt (H * ((t : ℝ) - s))} :=
      isClosed_le (continuous_apply s) ((continuous_apply t).add continuous_const)
    exact hclosed.mem_of_mapClusterPt hcluster (hmod s t hst)
  have hcount := countable_not_continuousAt_of_sqrt_modulus D hH hDmod
  obtain ⟨S, hS, hdense, hbot, htop⟩ := exists_countable_dense_bot_top I
  let T : Set I := S ∪ {t | ¬ ContinuousAt D t}
  have hT : T.Countable := hS.union hcount
  obtain ⟨φ, hφ, hlim⟩ := hcluster.exists_subseq_tendsto_on_countable hT
  refine ⟨φ, hφ, D, ?_, hDmod, hcount⟩
  apply Filter.tendsto_pointwise_of_dense_of_eventually_order_modulus
    (fun n => f (φ n)) D (fun x => Real.sqrt (H * x))
    (by fun_prop) (by simp) (fun s t hst => hφ.tendsto_atTop.eventually (hmod s t hst))
    (hdense.mono subset_union_left)
    (fun t ht => Or.inl (hbot t ht)) (fun t ht => Or.inl (htop t ht))
    (fun t ht => Or.inr ht) hlim

end Real

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v

section CompactStability
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {R : MetricFlowPair.{u} (I none)}

/-- In every time restriction, transport along `e` does not increase the within-distance of the
slots `some n` and `none` retaining any set on which `e` is defined. The time restriction of the
transported correspondence and the transport of the time restriction carry the same data. -/
theorem fDistanceWithin_restrictTime_transportLimit_le
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (e : (P none).AEIsometry R) (n : ℕ) {B K : Set ℝ} (hB : B ⊆ A)
    (hK : e.IsFullyDefinedOn K) :
    ((transportLimit C e).restrictTime hB).fDistanceWithin (some n) none
        (withLimit P R (some n)).conjugate (withLimit P R none).conjugate K ≤
      (C.restrictTime hB).fDistanceWithin (some n) none (P (some n)).conjugate
        (P none).conjugate K := by
  refine MetricFlow.Correspondence.le_fDistanceWithin fun r B₀ => ?_
  let B₁ := transportLimitComparison (C.restrictTime hB) e n hK B₀
  let B₂ : ((transportLimit C e).restrictTime hB).AdmissibleComparison (some n) none
      (withLimit P R (some n)).conjugate (withLimit P R none).conjugate K r :=
    ⟨B₁.positive, B₁.exceptional, B₁.measurable_exceptional, B₁.exceptional_subset,
      B₁.retained, fun t ht => ⟨(B₁.defined ht).1, ⟨(B₁.defined ht).2.1.1, (B₁.defined ht).2.2⟩,
        (B₁.defined ht).2.1.2⟩, B₁.coupling, B₁.isCoupling, B₁.volume_le, B₁.kernel_cost_le⟩
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison B₂

/-- Convergence on compact time-intervals retaining a set on which `e` is defined transports to
the new limit, in the transported correspondence. This is the compact-interval analogue of
`Bamler.MetricFlowPair.ConvergesWithin.transportLimit`. -/
theorem ConvergesWithinOnCompacts.transportLimit
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) (e : (P none).AEIsometry R)
    (hJ : e.IsFullyDefinedOn J) :
    ConvergesWithinOnCompacts (withLimit P R) (MetricFlowPair.transportLimit C e) J := by
  refine (convergesWithinOnCompacts_iff _ _ _).mpr fun a b hab => ?_
  obtain ⟨hnull, hev, hlim⟩ := (convergesWithinOnCompacts_iff P C J).mp h a b hab
  exact ⟨hnull, hev, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => fDistanceWithin_restrictTime_transportLimit_le C e n
      inter_subset_left fun t ht => hJ ht.1⟩

/-- The restriction of a correspondence to a window inherits separable slices. -/
private theorem separable_restrictTime
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    [∀ t, SeparableSpace (C.Space t)] {B : Set ℝ} (hB : B ⊆ A) (t : B) :
    SeparableSpace ((C.restrictTime hB).Space t) :=
  inferInstanceAs (SeparableSpace (C.Space ⟨t, hB t.2⟩))

/-- The restriction of a correspondence to a window inherits complete slices. -/
private theorem complete_restrictTime
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    [∀ t, CompleteSpace (C.Space t)] {B : Set ℝ} (hB : B ⊆ A) (t : B) :
    CompleteSpace ((C.restrictTime hB).Space t) :=
  inferInstanceAs (CompleteSpace (C.Space ⟨t, hB t.2⟩))

/-- Convergence on compact time-intervals and concentrated source flows preserve the kernel
variance bound at every ordered pair of retained limit times, over an interval limit domain.

Source: adapted from main's `ConvergesWithin.kernel_variance_le` (`PairConcentrationStability`).
Exactly what changed: the hypothesis is convergence on compact time-intervals over an
order-connected limit domain; main's `Correspondence.kernel_variance_le_of_tendsto_within` is
applied to the restriction of the correspondence to the window `[s, t]`, with the eventual
source embeddings and the within-distance limit taken from the window clause of
`ConvergesWithinOnCompacts`. -/
theorem ConvergesWithinOnCompacts.kernel_variance_le
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)] (hI : (I none).OrdConnected)
    (h : ConvergesWithinOnCompacts P C J) {H : NNReal}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H)
    (s t : (P none).times) (hs : (s : ℝ) ∈ J) (ht : (t : ℝ) ∈ J)
    (hst : s ≤ t) (x y : (P none).flow.Slice t) :
    metricVariance ((P none).flow.kernel s t hst x) ((P none).flow.kernel s t hst y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
  have hab : Icc (s : ℝ) t ⊆ I none :=
    hI.out ((P none).subset s.2) ((P none).subset t.2)
  obtain ⟨-, hev, hlim⟩ := h s t hab
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hsI : (s : ℝ) ∈ J ∩ Icc (s : ℝ) t := ⟨hs, le_rfl, hst⟩
  have htI : (t : ℝ) ∈ J ∩ Icc (s : ℝ) t := ⟨ht, hst, le_rfl⟩
  let D := C.restrictTime (inter_subset_left : A ∩ Icc (s : ℝ) t ⊆ A)
  have hsN (n : ℕ) : (s : ℝ) ∈ D.times (some (n + N)) :=
    ⟨((hN (n + N) (Nat.le_add_left N n)).2 hsI).1,
      C.subset_ambient _ ((hN (n + N) (Nat.le_add_left N n)).2 hsI).1, hsI.2⟩
  have htN (n : ℕ) : (t : ℝ) ∈ D.times (some (n + N)) :=
    ⟨((hN (n + N) (Nat.le_add_left N n)).2 htI).1,
      C.subset_ambient _ ((hN (n + N) (Nat.le_add_left N n)).2 htI).1, htI.2⟩
  have hsj : (s : ℝ) ∈ D.times none :=
    ⟨((hN N le_rfl).2 hsI).2, (hsN 0).2⟩
  have htj : (t : ℝ) ∈ D.times none :=
    ⟨((hN N le_rfl).2 htI).2, (htN 0).2⟩
  let sA : (A ∩ Icc (s : ℝ) t : Set ℝ) := ⟨s, (hsN 0).2⟩
  let tA : (A ∩ Icc (s : ℝ) t : Set ℝ) := ⟨t, (htN 0).2⟩
  have := separable_restrictTime C (inter_subset_left : A ∩ Icc (s : ℝ) t ⊆ A) sA
  have := separable_restrictTime C (inter_subset_left : A ∩ Icc (s : ℝ) t ⊆ A) tA
  have hx : x ∈ ((P none).conjugate.probability t : Measure _).support := by
    rw [(P none).fullSupport]
    trivial
  have hy : y ∈ ((P none).conjugate.probability t : Measure _).support := by
    rw [(P none).fullSupport]
    trivial
  exact D.kernel_variance_le_of_tendsto_within (fun o => (P o).conjugate)
    (fun n => some (n + N)) none sA tA hsN htN hsj htj hst hsI htI
    (hlim.comp (tendsto_add_atTop_nat N)) (fun n => hH (n + N)) x y hx hy

/-- Convergence on compact time-intervals retaining every stage of an increasing family that
covers the actual limit domain preserves H-concentration on the limit, over an interval limit
domain.

Source: adapted from main's `isHConcentrated_of_convergesWithin_increasing`
(`PairIncreasingConcentration`). Exactly what changed: convergence on compact time-intervals
over an order-connected limit domain replaces whole-domain convergence, and
`ConvergesWithinOnCompacts.kernel_variance_le` replaces `ConvergesWithin.kernel_variance_le`. -/
theorem ConvergesWithinOnCompacts.isHConcentrated
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)] (hI : (I none).OrdConnected)
    {K : ℕ → Set ℝ} (hK : Monotone K) (h : ∀ k, ConvergesWithinOnCompacts P C (K k))
    (hcover : (P none).times ⊆ ⋃ k, K k) {H : NNReal}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H) :
    (P none).flow.IsHConcentrated H := by
  intro s t hst x y
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover s.2)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover t.2)
  exact (h (max i j)).kernel_variance_le hI hH s t (hK (le_max_left i j) hi)
    (hK (le_max_right i j) hj) hst x y

/-- The singleton window at a limit time: the restricted correspondence eventually embeds the
time for the sources and the limit, and its within-distance tends to zero. -/
private theorem ConvergesWithinOnCompacts.singleton_data
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) (t : (P none).times) (htJ : (t : ℝ) ∈ J) :
    ∃ N : ℕ, (∀ n, (t : ℝ) ∈
        (C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)).times (some (n + N))) ∧
      (t : ℝ) ∈ (C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)).times none ∧
      (∀ n, Icc (t : ℝ) t ⊆ I (some (n + N))) ∧
      Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)).fDistanceWithin
        (some (n + N)) none (P (some (n + N))).conjugate (P none).conjugate (J ∩ Icc (t : ℝ) t))
        atTop (𝓝 0) := by
  have hab : Icc (t : ℝ) t ⊆ I none := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr ((P none).subset t.2)
  obtain ⟨-, hev, hlim⟩ := h t t hab
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have htI : (t : ℝ) ∈ J ∩ Icc (t : ℝ) t := ⟨htJ, le_rfl, le_rfl⟩
  have htN (n : ℕ) : (t : ℝ) ∈
      (C.restrictTime (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A)).times (some (n + N)) :=
    ⟨((hN (n + N) (Nat.le_add_left N n)).2 htI).1,
      C.subset_ambient _ ((hN (n + N) (Nat.le_add_left N n)).2 htI).1, htI.2⟩
  exact ⟨N, htN, ⟨((hN N le_rfl).2 htI).2, (htN 0).2⟩,
    fun n => (hN (n + N) (Nat.le_add_left N n)).1, hlim.comp (tendsto_add_atTop_nat N)⟩

/-- Convergence on compact time-intervals passes eventual variance bounds of the sources to the
limit at every retained limit time.

Source: adapted from main's `ConvergesWithin.variance_le` (`PairProbabilityStability`). Exactly
what changed: convergence on compact time-intervals replaces whole-domain convergence; main's
`Correspondence.variance_le_of_tendsto_within` is applied to the restriction of the
correspondence to the singleton window `{t}`; the source bounds are required only eventually. -/
theorem ConvergesWithinOnCompacts.variance_le
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithinOnCompacts P C J) (t : (P none).times) (htJ : (t : ℝ) ∈ J)
    {V : ℝ≥0∞}
    (hv : ∀ᶠ n in atTop, ∀ ht : (t : ℝ) ∈ (P (some n)).times,
      (P (some n)).conjugate.variance ⟨t, ht⟩ ≤ V) :
    (P none).conjugate.variance t ≤ V := by
  obtain ⟨N, htN, htj, -, hlim⟩ := h.singleton_data t htJ
  let tA : (A ∩ Icc (t : ℝ) t : Set ℝ) := ⟨t, (htN 0).2⟩
  have := separable_restrictTime C (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A) tA
  exact (C.restrictTime inter_subset_left).variance_le_of_tendsto_within
    (fun o => (P o).conjugate) (fun n => some (n + N)) none tA htN htj
    (show (t : ℝ) ∈ J ∩ Icc (t : ℝ) t from ⟨htJ, le_rfl, le_rfl⟩)
    hlim tendsto_const_nhds ((tendsto_add_atTop_nat N).eventually hv |>.mono fun n hn => hn _)

/-- Convergence on compact time-intervals passes eventual terminal metric-measure bounds of the
sources to the limit at every retained limit time.

Source: adapted from main's `ConvergesWithin.hasVarianceMassBounds` (`PairProbabilityStability`).
Exactly what changed: convergence on compact time-intervals replaces whole-domain convergence;
main's `Correspondence.hasVarianceMassBounds_of_tendsto_within` is applied to the restriction of
the correspondence to the singleton window `{t}`; the source bounds are required only
eventually. -/
theorem ConvergesWithinOnCompacts.hasVarianceMassBounds
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, CompleteSpace (C.Space t)] [∀ t, SeparableSpace (C.Space t)]
    (h : ConvergesWithinOnCompacts P C J) (t : (P none).times) (htJ : (t : ℝ) ∈ J)
    {r : ℝ} {V : NNReal} {b : ℝ → ℝ}
    (hv : ∀ᶠ n in atTop, ∀ ht : (t : ℝ) ∈ (P (some n)).times,
      Compactness.HasVarianceMassBounds ((P (some n)).conjugate.probability ⟨t, ht⟩) r V b) :
    Compactness.HasVarianceMassBounds ((P none).conjugate.probability t) r V b := by
  obtain ⟨N, htN, htj, -, hlim⟩ := h.singleton_data t htJ
  let tA : (A ∩ Icc (t : ℝ) t : Set ℝ) := ⟨t, (htN 0).2⟩
  have := separable_restrictTime C (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A) tA
  have := complete_restrictTime C (inter_subset_left : A ∩ Icc (t : ℝ) t ⊆ A) tA
  exact (C.restrictTime inter_subset_left).hasVarianceMassBounds_of_tendsto_within
    (fun o => (P o).conjugate) (fun n => some (n + N)) none tA htN htj
    (show (t : ℝ) ∈ J ∩ Icc (t : ℝ) t from ⟨htJ, le_rfl, le_rfl⟩)
    hlim ((tendsto_add_atTop_nat N).eventually hv |>.mono fun n hn => hn _)

/-- Convergence on compact time-intervals gives convergence of the total original means
`meanDistanceAt` to the actual limit mean at every retained limit time, when the variances are
eventually finite. Through the singleton window, the intrinsic distance of the actual restricted
pairs tends to zero (`fDistance_restrict_le_fDistanceWithin`), and
`tendsto_meanDistance_of_tendsto_fDistance` applies. -/
theorem ConvergesWithinOnCompacts.tendsto_meanDistanceAt
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) (t : (P none).times) (htJ : (t : ℝ) ∈ J)
    (hfin : ∀ᶠ n in atTop, ∀ ht : (t : ℝ) ∈ (P (some n)).times,
      (P (some n)).conjugate.variance ⟨t, ht⟩ ≠ ∞)
    (hfinQ : (P none).conjugate.variance t ≠ ∞) :
    Tendsto (fun n => (P (some n)).meanDistanceAt t) atTop
      (𝓝 ((P none).conjugate.meanDistance t)) := by
  have hab : Icc (t : ℝ) t ⊆ I none := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr ((P none).subset t.2)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hfin
  obtain ⟨N₁, htN, -, hsub, hlim⟩ := h.singleton_data t htJ
  have htP (n : ℕ) : (t : ℝ) ∈ (P (some (n + N₀ + N₁))).times :=
    C.subset_domain _ (htN (n + N₀)).1
  let R' (n : ℕ) : MetricFlowPair.{u} (Icc (t : ℝ) t) :=
    (P (some (n + N₀ + N₁))).restrict (hsub (n + N₀))
  let Q' : MetricFlowPair.{u} (Icc (t : ℝ) t) := (P none).restrict hab
  have hnull : volume (Icc (t : ℝ) t \ A) = 0 := by
    rw [Icc_self]
    exact measure_mono_null sdiff_subset (measure_singleton _)
  have hd : Tendsto (fun n => fDistance (R' n) Q' (J ∩ Icc (t : ℝ) t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim.comp (tendsto_add_atTop_nat N₀)) (fun _ => bot_le) fun n =>
        fDistance_restrict_le_fDistanceWithin (J := J) P C (n + N₀ + N₁) (hsub (n + N₀)) hab
          hnull
  let tQ : Q'.times := ⟨t, ⟨le_rfl, le_rfl⟩, t.2⟩
  have hfinN (n : ℕ) : (P (some (n + N₀ + N₁))).conjugate.variance ⟨t, htP n⟩ ≠ ∞ :=
    hN₀ (n + N₀ + N₁) (by omega) (htP n)
  have hm := tendsto_meanDistance_of_tendsto_fDistance R' Q' hd tQ ⟨htJ, le_rfl, le_rfl⟩
    (fun n => ⟨⟨le_rfl, le_rfl⟩, htP n⟩)
    (fun n => metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ (hfinN n))
    (metricMeanDistance_ne_top_of_metricVariance_ne_top _ _ hfinQ)
  have hm' : Tendsto (fun n => (P (some (n + N₀ + N₁))).meanDistanceAt t) atTop
      (𝓝 ((P none).conjugate.meanDistance t)) :=
    hm.congr fun n => (meanDistanceAt_of_mem (P (some (n + N₀ + N₁))) (htP n)).symm
  rw [← tendsto_add_atTop_iff_nat (N₀ + N₁)]
  refine hm'.congr fun n => ?_
  rw [add_assoc]

end CompactStability

end Bamler.MetricFlowPair

namespace MeasureTheory

/-- **Compact continuity stages along a window exhaustion.** Let `I` be covered by an increasing
family of compact windows `W k ⊆ I` (so `I` may have infinite measure), and let `D : I → ℝ` have
countably many discontinuities. Then there are increasing compact stages `K k ⊆ W k`, on each of
which `D` is continuous, with `volume (W k \ K k) → 0`, whose union contains ANY prescribed
countable subset of `I`. Each window is treated by
`exists_compact_continuity_conull_containing_countable`; the stage `K k` is a finite union of
the window exhaustions at one increasing depth. -/
theorem exists_compact_continuity_stages_of_window_exhaustion {I T : Set ℝ}
    (W : ℕ → Set ℝ) (hW : Monotone W) (hWc : ∀ k, IsCompact (W k) ∧ W k ⊆ I)
    (hcover : I ⊆ ⋃ k, W k) (D : I → ℝ) (hD : {t | ¬ ContinuousAt D t}.Countable)
    (hT : T.Countable) (hTI : T ⊆ I) :
    ∃ K : ℕ → Set ℝ, Monotone K ∧
      (∀ k, IsCompact (K k) ∧ K k ⊆ W k ∧ ContinuousOn D {t | (t : ℝ) ∈ K k}) ∧
      Tendsto (fun k => volume (W k \ K k)) atTop (𝓝 0) ∧ T ⊆ ⋃ k, K k := by
  classical
  let Dk (k : ℕ) : W k → ℝ := fun t => D ⟨t, (hWc k).2 t.2⟩
  have hDk (k : ℕ) : {t | ¬ ContinuousAt (Dk k) t}.Countable := by
    refine (hD.preimage (inclusion_injective (hWc k).2)).mono fun t ht => ?_
    exact fun hc => ht (hc.comp (continuous_inclusion (hWc k).2).continuousAt)
  have hex (k : ℕ) := exists_compact_continuity_conull_containing_countable
    (hWc k).1.measurableSet (hWc k).1.measure_lt_top.ne (Dk k) (hDk k)
    (hT.mono inter_subset_left : (T ∩ W k).Countable) inter_subset_right
  choose L hLmono hL hLv _ hTL using hex
  have hev (k : ℕ) : ∀ᶠ m in atTop, volume (W k \ L k m) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
    (hLv k).eventually (eventually_le_nhds (ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) k)))
  choose N hN using fun k => eventually_atTop.mp (hev k)
  let M (k : ℕ) : ℕ := k + ∑ j ∈ Finset.range (k + 1), N j
  have hMmono : Monotone M := fun k k' hkk' => add_le_add hkk'
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega)))
  have hMN (k : ℕ) : N k ≤ M k :=
    le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (N j)) (Finset.self_mem_range_succ k))
  have hMk (k : ℕ) : k ≤ M k := Nat.le_add_right k _
  let K (k : ℕ) : Set ℝ := ⋃ j ∈ Finset.range (k + 1), L j (M k)
  have hLK (k : ℕ) : L k (M k) ⊆ K k := subset_biUnion_of_mem (u := fun j => L j (M k))
    (Finset.mem_coe.mpr (Finset.self_mem_range_succ k))
  refine ⟨K, fun k k' hkk' => ?_, fun k => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine iUnion₂_subset fun j hj => ?_
    refine (hLmono j (hMmono hkk')).trans (subset_biUnion_of_mem (u := fun j => L j (M k'))
      (Finset.mem_coe.mpr ?_))
    simp only [Finset.mem_range] at hj ⊢
    omega
  · exact (Finset.range (k + 1)).isCompact_biUnion fun j _ => (hL j (M k)).1
  · refine iUnion₂_subset fun j hj => (hL j (M k)).2.1.trans (hW ?_)
    simp only [Finset.mem_range] at hj
    omega
  · have hset : {t : I | (t : ℝ) ∈ K k} =
        ⋃ j : Finset.range (k + 1), {t : I | (t : ℝ) ∈ L j (M k)} := by
      ext t
      simp [K]
    rw [hset]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun j => (hL j (M k)).1.isClosed.preimage continuous_subtype_val) fun j => ?_
    exact (Bamler.MetricFlowPair.continuousOn_setOf_coe_mem_iff D
      ((hL j (M k)).2.1.trans (hWc j).2)).mpr
        ((Bamler.MetricFlowPair.continuousOn_setOf_coe_mem_iff (Dk j) (hL j (M k)).2.1).mp
          (hL j (M k)).2.2)
  · have hpow : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ => bot_le)
      fun k => ?_
    exact (measure_mono (sdiff_subset_sdiff_right (hLK k))).trans (hN k (M k) (hMN k))
  · intro t ht
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover (hTI ht))
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hTL j ⟨ht, hj⟩)
    let k := max j m
    refine mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr
      ⟨j, ?_, hLmono j ((le_max_right j m).trans (hMk k)) hm⟩⟩
    simp only [Finset.mem_range]
    omega

end MeasureTheory

namespace Bamler.MetricFlowPair
open MetricFlow
universe u

section Varying
variable {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}

/-- The total mean of a pair at a real time is nonnegative. -/
theorem meanDistanceAt_nonneg {K : Set ℝ} (P : MetricFlowPair.{u} K) (t : ℝ) :
    0 ≤ P.meanDistanceAt t := by
  unfold meanDistanceAt
  split_ifs
  · exact P.conjugate.meanDistance_nonneg _
  · exact le_rfl

/-- **Eventual variance bound at a limit time.** For original pairs fully defined over intervals
`I n ⊆ Iic T`, `T = sSup Iinf`, converging to `Iinf` (inclusion half of pointwise eventual
membership), in `F^{Iinf ∩ {T}}_{I n}(H, V, b, r)`, every limit time is eventually an actual
original time with variance at most `V r² + H (T - t)`: below `T` by the propagated past bound
(the original tops eventually exceed `t`), at `T ∈ Iinf` by the retained terminal bound. -/
theorem eventually_variance_le_of_varying (hI : ∀ n, (I n).OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf)) (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) {t : ℝ} (ht : t ∈ Iinf) :
    ∀ᶠ n in atTop, ∃ htP : t ∈ (P n).times, (P n).conjugate.variance ⟨t, htP⟩ ≤
      ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t)) := by
  rcases (le_csSup hbdd ht).lt_or_eq with htT | htT
  · filter_upwards [hmem t ht, eventually_lt_sSup hsup hmem htT ⟨t, ht⟩] with n hn hlt
    refine ⟨hfull n hn, ?_⟩
    have hbI : BddAbove (I n) := ⟨sSup Iinf, fun _ hs => hsup n hs⟩
    refine ((hP n).variance_le_of_lt (hI n) hbI ⟨t, hfull n hn⟩ hlt).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hle : sSup (I n) ≤ sSup Iinf := csSup_le ⟨t, hn⟩ fun _ hs => hsup n hs
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right hle t) H.property
    exact (add_le_add_iff_left _).mpr this
  · have hT : sSup Iinf ∈ Iinf := htT ▸ ht
    filter_upwards [hmem t ht] with n hn
    refine ⟨hfull n hn, ?_⟩
    have hsupn : sSup (I n) = sSup Iinf := le_antisymm (csSup_le ⟨_, hn⟩ fun _ hs => hsup n hs)
      (htT ▸ le_csSup ⟨sSup Iinf, fun _ hs => hsup n hs⟩ hn)
    have hJ : sSup (I n) ∈ Iinf ∩ {sSup Iinf} := by
      rw [hsupn]
      exact ⟨hT, rfl⟩
    have heq : (⟨t, hfull n hn⟩ : (P n).times) = ⟨sSup (I n), (hP n).fully hJ⟩ :=
      Subtype.ext (htT.trans hsupn.symm)
    rw [heq]
    refine ((hP n).terminal hJ).1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← htT, sub_self, mul_zero, add_zero]

/-- **Journal Lemma 7.12, first assertion, over varying intervals.** Original pairs fully defined
over intervals `I n ⊆ Iic (sSup Iinf)` converging to `Iinf` (inclusion half), in
`F^{Iinf ∩ {sSup Iinf}}_{I n}(H, V, b, r)`, have ONE strict subsequence whose total means
`meanDistanceAt` converge at EVERY limit time. The limit `D` is nonnegative with the bound
`√(V r² + H (sSup Iinf - t))`, has the `√H` modulus, and countably many discontinuities. The
original means satisfy the modulus only eventually
(`Real.exists_subseq_tendsto_of_eventually_sqrt_modulus`). -/
theorem exists_subseq_tendsto_meanDistanceAt_of_varying
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Iinf → ℝ,
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
      (∀ t, 0 ≤ D t ∧ D t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t))) ∧
      (∀ s t : Iinf, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable := by
  let f (n : ℕ) (t : Iinf) : ℝ := (P n).meanDistanceAt t
  have hup (t : Iinf) : ∀ᶠ n in atTop,
      f n t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t)) := by
    filter_upwards [eventually_variance_le_of_varying hI hbdd hsup hmem P hfull hP t.2]
      with n ⟨htP, hv⟩
    change (P n).meanDistanceAt t ≤ _
    rw [meanDistanceAt_of_mem _ htP]
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
    refine ((P n).conjugate.meanDistance_le_sqrt_variance _ hfin).trans (Real.sqrt_le_sqrt ?_)
    have hnonneg : 0 ≤ (V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t) :=
      add_nonneg (mul_nonneg V.property (sq_nonneg r))
        (mul_nonneg H.property (sub_nonneg.mpr (le_csSup hbdd t.2)))
    simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  have hfb (t : Iinf) : Bornology.IsBounded (range fun n => f n t) :=
    isBounded_iff_bddBelow_bddAbove.mpr ⟨⟨0, by
      rintro _ ⟨n, rfl⟩
      exact meanDistanceAt_nonneg _ _⟩, (isBoundedUnder_of_eventually_le (hup t)).bddAbove_range⟩
  have hmod (s t : Iinf) (hst : s ≤ t) : ∀ᶠ n in atTop,
      f n s ≤ f n t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) := by
    filter_upwards [hmem s s.2, eventually_variance_le_of_varying hI hbdd hsup hmem P hfull hP t.2]
      with n hs ⟨htP, hv⟩
    change (P n).meanDistanceAt s ≤ (P n).meanDistanceAt t + _
    rw [meanDistanceAt_of_mem _ (hfull n hs), meanDistanceAt_of_mem _ htP]
    exact (P n).conjugate.meanDistance_le_add (hP n).concentrated ⟨s, hfull n hs⟩ ⟨t, htP⟩ hst
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv)
  obtain ⟨φ, hφ, D, hlim, hDmod, hcount⟩ :=
    Real.exists_subseq_tendsto_of_eventually_sqrt_modulus hIinf f hfb H.property hmod
  exact ⟨φ, hφ, D, hlim, fun t => ⟨ge_of_tendsto (hlim t) (Eventually.of_forall fun n =>
    meanDistanceAt_nonneg _ _), le_of_tendsto (hlim t) (hφ.tendsto_atTop.eventually (hup t))⟩,
    hDmod, hcount⟩

/-- **Eventual controlled class on an arbitrary compact window.** For original pairs as in
journal Theorem 7.7 (intervals `I n ⊆ Iic (sSup Iinf)` converging to `Iinf`, class
`F^{Iinf ∩ {sSup Iinf}}_{I n}(H, V, b, r)`), every window `[c, d] ⊆ Iinf` has ONE pair of constants
`V'`, `b'` (with `b' > 0` on `(0, 1]`) such that eventually the restricted original pairs lie in
`F^{[c,d]}_{[c,d]}(H, V', b', r)`. Past windows use `eventually_window_compactnessBounds`
(`V' = V + H L`), windows reaching the retained top use `eventually_top_window_compactnessBounds`
(`V' = V`, `b' = b`), and empty windows are trivial. -/
theorem exists_eventually_Icc_window_compactnessBounds (hI : ∀ n, (I n).OrdConnected)
    (hbdd : BddAbove Iinf) (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) {c d : ℝ}
    (hW : Icc c d ⊆ Iinf) :
    ∃ V' : NNReal, ∃ b' : ℝ → ℝ, (∀ a ∈ Ioc (0 : ℝ) 1, 0 < b' a) ∧
      ∀ᶠ n in atTop, ∃ h : Icc c d ⊆ I n,
        ((P n).restrict h).CompactnessBounds (Icc c d) H V' b' r := by
  rcases lt_or_ge d c with hdc | hcd
  · have he : Icc c d = ∅ := Icc_eq_empty (not_le.mpr hdc)
    have hne (t : ℝ) : t ∉ Icc c d := by
      rw [he]
      exact notMem_empty t
    refine ⟨V, b, hb, Eventually.of_forall fun n => ⟨fun t ht => absurd ht (hne t), ?_⟩⟩
    exact
      { fully := fun t ht => absurd ht (hne t)
        concentrated :=
          MetricFlow.IsHConcentrated.restrict (P n).flow (hP n).concentrated inter_subset_right
        terminal := fun hT => absurd hT (hne _)
        left_limit := fun _ => ConjugateHeatFlow.leftVarianceLimsup_le_of_variance_bound _
          (H := H) fun t _ => absurd t.2.1 (hne _) }
  rcases (le_csSup hbdd (hW ⟨hcd, le_rfl⟩)).lt_or_eq with hdT | hdT
  · obtain ⟨L, b', hb', hev⟩ := eventually_window_compactnessBounds hI hsup hmem hr P hfull hP
      hcd hW hdT
    exact ⟨V + H * L, b', fun a ha => (hb' a ha).1, hev⟩
  · subst hdT
    exact ⟨V, b, hb, eventually_top_window_compactnessBounds hI hsup hmem P hfull hP hcd hW⟩

/-- **Windowed Cauchy subsequence from compact continuity stages (journal Lemma 7.12 over
varying intervals).** Let the original pairs `P n` live over varying intervals `I n` with total
means converging to `D` at every time of `Iinf`. Let `W k ⊆ Iinf` be increasing compact
intervals, and assume that for every `k` the restrictions of the originals to `W k` eventually
exist and lie in ONE controlled class `F^{W k}_{W k}(H, Vw k, bw k, r)`. Let `K k ⊆ W k` be
increasing compact sets on which `D` is continuous with `volume (W k \ K k) → 0`. Then ONE strict
subsequence is windowed Cauchy: for every `k` the restrictions to `W k` eventually exist and are
intrinsically Cauchy retaining `K k`. This is exactly the hypothesis of
`exists_limit_of_windowed_cauchy` (W-2).

Source: adapted from main's `exists_subsequence_cauchy_of_compact_continuity_exhaustion`
(`PairCompactExhaustionCauchy`) and `exists_subsequence_increasing_cauchy_of_pairwise_extraction`
(`PairDiagonalCauchy`); the error sequence `e` and the final tail argument are theirs. Exactly what
changed: the originals live over varying intervals and are compared only through their
restrictions to the windows, which exist only eventually (a tail of the current subsequence is
used); the pairwise relation is indexed by pairs `m ≤ k` (coded by `Nat.pair`) instead of by
one stage index, so that no comparison between different windows is needed. For a pair of
indices `m ≤ k`, the restrictions to `W m` of a tail of the current subsequence are compared by
main's `exists_subseq_fDistance_le_of_compact_mean_continuity` retaining `K k ∩ W m ⊇ K m`,
with error `volume (W k \ K k) ^ (1/2) + 2^{-k}`; main's diagonal
`Filter.exists_strictMono_diagonal_pairwise` combines them. -/
theorem exists_subsequence_windowed_cauchy_of_compact_continuity_stages
    {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H : NNReal} {r : ℝ} (hr : 0 < r)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (W K : ℕ → Set ℝ) (hW : Monotone W)
    (hWc : ∀ k, IsCompact (W k) ∧ (W k).OrdConnected ∧ W k ⊆ Iinf)
    (Vw : ℕ → NNReal) (bw : ℕ → ℝ → ℝ) (hbw : ∀ k, ∀ a ∈ Ioc (0 : ℝ) 1, 0 < bw k a)
    (hWb : ∀ k, ∀ᶠ n in atTop, ∃ h : W k ⊆ I n,
      ((P n).restrict h).CompactnessBounds (W k) H (Vw k) (bw k) r)
    (D : Iinf → ℝ)
    (hlim : ∀ t : Iinf, Tendsto (fun n => (P n).meanDistanceAt t) atTop (𝓝 (D t)))
    (hK : Monotone K)
    (hKc : ∀ k, IsCompact (K k) ∧ K k ⊆ W k ∧ ContinuousOn D {t | (t : ℝ) ∈ K k})
    (hKv : Tendsto (fun k => volume (W k \ K k)) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℕ, StrictMono δ ∧ ∀ k, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      ∃ (hi : W k ⊆ I (δ i)) (hj : W k ⊆ I (δ j)),
        fDistance ((P (δ i)).restrict hi) ((P (δ j)).restrict hj) (K k) < ε := by
  classical
  let e (k : ℕ) := volume (W k \ K k) ^ (1 / (2 : ℝ)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ k)
  have he : Tendsto e atTop (𝓝 0) := by
    have hroot := hKv.ennrpow_const (1 / (2 : ℝ))
    have hpow := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
    simpa only [e, Function.comp_apply, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ENNReal.ofReal_zero, zero_add] using hroot.add hpow
  let R (p i j : ℕ) : Prop := ∀ m k : ℕ, Nat.pair m k = p → m ≤ k →
    ∃ (hi : W m ⊆ I i) (hj : W m ⊆ I j),
      fDistance ((P i).restrict hi) ((P j).restrict hj) (K m) ≤ e k
  have hR : ∀ p (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ ∀ i j, R p (φ (ψ i)) (φ (ψ j)) := by
    intro p φ hφ
    obtain ⟨m, k, rfl⟩ : ∃ m k, p = Nat.pair m k := ⟨_, _, (Nat.pair_unpair p).symm⟩
    suffices hsuff : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i j, m ≤ k →
        ∃ (hi : W m ⊆ I (φ (ψ i))) (hj : W m ⊆ I (φ (ψ j))),
          fDistance ((P (φ (ψ i))).restrict hi) ((P (φ (ψ j))).restrict hj) (K m) ≤ e k by
      obtain ⟨ψ, hψ, h⟩ := hsuff
      refine ⟨ψ, hψ, fun i j m' k' hp hmk => ?_⟩
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.mp hp
      exact h i j hmk
    by_cases hmk : m ≤ k
    swap
    · exact ⟨id, strictMono_id, fun i j h => absurd h hmk⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually (hWb m))
    choose hsub hbd using hN
    let Q (i : ℕ) : MetricFlowPair.{u} (W m) :=
      (P (φ (i + N))).restrict (hsub (i + N) (Nat.le_add_left N i))
    have hQ (i : ℕ) : (Q i).CompactnessBounds (W m) H (Vw m) (bw m) r :=
      hbd (i + N) (Nat.le_add_left N i)
    let Dm : W m → ℝ := fun t => D ⟨t, (hWc m).2.2 t.2⟩
    have hKm : K k ∩ W m ⊆ W m := inter_subset_right
    have hDm : ContinuousOn Dm {t : W m | (t : ℝ) ∈ K k ∩ W m} :=
      (hKc k).2.2.comp (continuous_inclusion (hWc m).2.2).continuousOn fun t ht => ht.1
    have hlimm (t : (K k ∩ W m : Set ℝ)) : Tendsto (fun i => (Q i).conjugate.meanDistance
        ⟨t, (hQ i).fully (hKm t.2)⟩) atTop (𝓝 (Dm ⟨t, hKm t.2⟩)) := by
      have h1 := (hlim ⟨t, (hWc m).2.2 t.2.2⟩).comp
        (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N))
      refine h1.congr fun i => ?_
      exact meanDistanceAt_of_mem _ ((hQ i).fully (hKm t.2)).2
    obtain ⟨κ, hκ, hbound⟩ := exists_subseq_fDistance_le_of_compact_mean_continuity
      (hWc m).2.1 (hWc m).1.bddAbove hr (hbw m) Q hQ
      ((hKc k).1.inter_right (hWc m).1.isClosed) hKm Dm hDm hlimm
      (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k)
    refine ⟨fun i => κ i + N, fun a c hac => Nat.add_lt_add_right (hκ hac) N, fun i j _ =>
      ⟨hsub _ (Nat.le_add_left N (κ i)), hsub _ (Nat.le_add_left N (κ j)), ?_⟩⟩
    have hvol : volume (W m \ (K k ∩ W m)) ≤ volume (W k \ K k) :=
      measure_mono fun t ht => ⟨hW hmk ht.1, fun h => ht.2 ⟨h, ht.1⟩⟩
    calc fDistance (Q (κ i)) (Q (κ j)) (K m)
        ≤ fDistance (Q (κ i)) (Q (κ j)) (K k ∩ W m) :=
          fDistance_mono_retained _ _ fun t ht => ⟨hK hmk ht, (hKc m).2.1 ht⟩
      _ ≤ volume (W m \ (K k ∩ W m)) ^ (1 / (2 : ℝ)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
          hbound i j
      _ ≤ e k := by
          change _ ≤ volume (W k \ K k) ^ (1 / (2 : ℝ)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ k)
          gcongr
  obtain ⟨δ, hδ, hpair⟩ := Filter.exists_strictMono_diagonal_pairwise R hR
  refine ⟨δ, hδ, fun m ε hε => ?_⟩
  obtain ⟨k, hk, hmk⟩ := ((he.eventually_lt_const hε).and (eventually_ge_atTop m)).exists
  refine ⟨Nat.pair m k, fun i hi j hj => ?_⟩
  obtain ⟨hi', hj', hle⟩ := hpair (Nat.pair m k) i hi j hj m k rfl hmk
  exact ⟨hi', hj', hle.trans_lt hk⟩

/-- **Varying conull producer (W-3).** Journal Theorem 7.7 over varying intervals, windowed route:
the varying analogue of `exists_conull_subsequence_limit_with_mean_of_full_bounds`. Let the
ORIGINAL pairs `P n` be fully defined over intervals `I n ⊆ Iic T`, `T = sSup Iinf`, converging to
the interval `Iinf` (bounded above, possibly with an unbounded past and a non-attained top) by
pointwise eventual membership, in `F^{Iinf ∩ {T}}_{I n}(H, V, b, r)`. Let `S ⊆ Iinf` be countable.
Then there are ONE strict subsequence `φ` and:

* the limit `D` of the original total means `meanDistanceAt` at EVERY limit time, with the bound
  `√(V r² + H (T - t))`, the `√H` modulus and countably many discontinuities;
* increasing compact windows `W k ⊆ Iinf` exhausting every compact interval of `Iinf`, each
  eventually inside the original intervals;
* increasing compact stages `K k ⊆ W k` on which `D` is continuous, with
  `volume (W k \ K k) → 0`, whose union retains `S`, the top when attained, every rational time
  and every discontinuity of `D`;
* an actual limit pair `Q` over `Iinf` with actual time domain EXACTLY `⋃ k, K k`, H-concentrated,
  with the affine variance bound and mean EXACTLY `D` at every actual time;
* ONE complete separable correspondence of the ORIGINAL subsequence and `Q`, embedding all of
  `Q.times`, realizing convergence on compact time-intervals (`ConvergesWithinOnCompacts`)
  retaining EVERY stage `K k`.

Route: varying Lemma 7.12 (i) (`exists_subseq_tendsto_meanDistanceAt_of_varying`), compact
windows (`Set.OrdConnected.exists_Icc_exhaustion`) with eventual classes
(`exists_eventually_Icc_window_compactnessBounds`), stages
(`MeasureTheory.exists_compact_continuity_stages_of_window_exhaustion`), the windowed Cauchy
diagonal (`exists_subsequence_windowed_cauchy_of_compact_continuity_stages`), W-2
(`exists_limit_and_window_convergence_of_windowed_cauchy`), the conull restriction of its limit
to `⋃ k, K k` transported by `ConvergesWithinOnCompacts.transportLimit`, and the compact-interval
stability lemmas for concentration, variance and mean. All-times filling is W-4. -/
theorem exists_varying_conull_subsequence_limit_with_mean
    {I : ℕ → Set ℝ} {Iinf S : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t, t ∈ Iinf ↔ ∀ᶠ n in atTop, t ∈ I n)
    (hS : S.Countable) (hSI : S ⊆ Iinf)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Iinf → ℝ,
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
      (∀ t, 0 ≤ D t ∧ D t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t))) ∧
      (∀ s t : Iinf, s ≤ t → D s ≤ D t + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ W K : ℕ → Set ℝ, Monotone W ∧
        (∀ k, IsCompact (W k) ∧ (W k).OrdConnected ∧ W k ⊆ Iinf) ∧
        (∀ a c : ℝ, Icc a c ⊆ Iinf → ∃ k, Icc a c ⊆ W k) ∧
        (∀ k, ∀ᶠ n in atTop, W k ⊆ I (φ n)) ∧
        Monotone K ∧ (∀ k, IsCompact (K k) ∧ K k ⊆ W k ∧ ContinuousOn D {t | (t : ℝ) ∈ K k}) ∧
        Tendsto (fun k => volume (W k \ K k)) atTop (𝓝 0) ∧
        S ∪ (Iinf ∩ {sSup Iinf}) ∪ (Iinf ∩ range ((↑) : ℚ → ℝ)) ∪
          ((↑) '' {t | ¬ ContinuousAt D t}) ⊆ ⋃ k, K k ∧
        ∃ Q : MetricFlowPair.{u} Iinf, Q.times = ⋃ k, K k ∧ Q.flow.IsHConcentrated H ∧
          (∀ t, Q.conjugate.variance t ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t))) ∧
          (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
          ∃ C : MetricFlow.Correspondence.{u, u}
              (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) Iinf,
            (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
            C.times none = Q.times ∧
            ∀ k, ConvergesWithinOnCompacts
              (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C (K k) := by
  classical
  have hmem' : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n := fun t ht => (hmem t).mp ht
  -- the mean limit at every limit time
  obtain ⟨α, hα, D, hlim, hDb, hDm, hDc⟩ :=
    exists_subseq_tendsto_meanDistanceAt_of_varying hI hIinf hbdd hsup hmem' P hfull hP
  -- compact windows with eventual controlled classes
  obtain ⟨a, c, ha, hc, hsub, hcof⟩ := hIinf.exists_Icc_exhaustion
  let W (k : ℕ) : Set ℝ := Icc (a k) (c k)
  have hW : Monotone W := fun k k' h => Icc_subset_Icc (ha h) (hc h)
  have hWc (k : ℕ) : IsCompact (W k) ∧ (W k).OrdConnected ∧ W k ⊆ Iinf :=
    ⟨isCompact_Icc, ordConnected_Icc, hsub k⟩
  have hexh (x y : ℝ) (hxy : Icc x y ⊆ Iinf) : ∃ k, Icc x y ⊆ W k := (hcof x y hxy).exists
  have hcover : Iinf ⊆ ⋃ k, W k := fun t ht => by
    obtain ⟨k, hk⟩ := hexh t t (by rw [Icc_self]; exact singleton_subset_iff.mpr ht)
    exact mem_iUnion.mpr ⟨k, hk ⟨le_rfl, le_rfl⟩⟩
  choose Vw bw hbw hWb using fun k =>
    exists_eventually_Icc_window_compactnessBounds hI hbdd hsup hmem' hr hb P hfull hP (hsub k)
  -- compact continuity stages retaining the countable set
  let T' : Set ℝ := S ∪ (Iinf ∩ {sSup Iinf}) ∪ (Iinf ∩ range ((↑) : ℚ → ℝ)) ∪
    ((↑) '' {t | ¬ ContinuousAt D t})
  have hT' : T'.Countable :=
    ((hS.union ((countable_singleton _).mono inter_subset_right)).union
      ((countable_range _).mono inter_subset_right)).union (hDc.image _)
  have hT'I : T' ⊆ Iinf :=
    union_subset (union_subset (union_subset hSI inter_subset_left) inter_subset_left)
      (by rintro _ ⟨t, _, rfl⟩; exact t.2)
  obtain ⟨K, hK, hKc, hKv, hTK⟩ :=
    MeasureTheory.exists_compact_continuity_stages_of_window_exhaustion W hW
      (fun k => ⟨(hWc k).1, (hWc k).2.2⟩) hcover D hDc hT' hT'I
  -- the windowed Cauchy subsequence
  obtain ⟨δ, hδ, hcau⟩ := exists_subsequence_windowed_cauchy_of_compact_continuity_stages
    (I := I ∘ α) hr (fun n => P (α n)) W K hW hWc Vw bw hbw
    (fun k => hα.tendsto_atTop.eventually (hWb k)) D hlim hK hKc hKv
  -- the windowed limit (W-2)
  obtain ⟨φ', hφ', hφ'W, Q₀, hQ₀, C₀, hC₀c, hC₀s, hC₀n, -, hconv₀⟩ :=
    exists_limit_and_window_convergence_of_windowed_cauchy (I := I ∘ α ∘ δ) hIinf
      (fun n => P (α (δ n))) W hW (fun k => ⟨(hWc k).1, (hWc k).2.1⟩) (fun k => (hWc k).2.2)
      hexh K hK (fun k => (hKc k).2.1) hcau
  let φ : ℕ → ℕ := fun n => α (δ (φ' n))
  have hφ : StrictMono φ := hα.comp (hδ.comp hφ')
  -- restrict the limit to the union of the stages
  have hLQ : (⋃ k, K k) ⊆ Q₀.times := hQ₀
  have hnull : volume (Iinf \ ⋃ k, K k) = 0 := by
    refine measure_mono_null (t := ⋃ k, W k \ ⋃ k, K k) (fun t ht => ?_)
      (measure_iUnion_null fun k => ?_)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ht.1)
      exact mem_iUnion.mpr ⟨k, hk, ht.2⟩
    · refine le_antisymm (ge_of_tendsto hKv (eventually_atTop.mpr ⟨k, fun j hj =>
        measure_mono fun t ht => ⟨hW hj ht.1, fun h => ht.2 (mem_iUnion.mpr ⟨j, h⟩)⟩⟩)) bot_le
  let Q : MetricFlowPair.{u} Iinf := Q₀.conullRestrict hLQ hnull
  let e := Q₀.conullRestrictIsometry hLQ hnull
  have hconv (k : ℕ) : ConvergesWithinOnCompacts
      (withLimit (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q₀) Q) (transportLimit C₀ e)
      (K k) :=
    (hconv₀ k).transportLimit e (subset_iUnion K k)
  have : ∀ t, SeparableSpace ((transportLimit C₀ e).Space t) := hC₀s
  -- concentration, variance and mean of the limit
  have hQH : Q.flow.IsHConcentrated H :=
    ConvergesWithinOnCompacts.isHConcentrated hIinf hK hconv subset_rfl
      (fun n => (hP (φ n)).concentrated)
  have hev (t : ℝ) (ht : t ∈ Iinf) := hφ.tendsto_atTop.eventually
    (eventually_variance_le_of_varying hI hbdd hsup hmem' P hfull hP ht)
  have hQv (t : Q.times) : Q.conjugate.variance t ≤
      ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t)) := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp t.2
    exact (hconv k).variance_le t hk ((hev t (Q.subset t.2)).mono fun n hn _ => hn.choose_spec)
  have hQm (t : Q.times) : Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩ := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp t.2
    have h1 := (hconv k).tendsto_meanDistanceAt t hk
      ((hev t (Q.subset t.2)).mono fun n hn _ =>
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn.choose_spec)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQv t))
    exact tendsto_nhds_unique h1 ((hlim ⟨t, Q.subset t.2⟩).comp (hδ.comp hφ').tendsto_atTop)
  have htimes : (transportLimit C₀ e).times none = Q.times := by
    change C₀.times none ∩ (⋃ k, K k) = ⋃ k, K k
    rw [hC₀n]
    exact inter_eq_right.mpr hLQ
  refine ⟨φ, hφ, D, fun t => (hlim t).comp (hδ.comp hφ').tendsto_atTop, hDb, hDm, hDc, W, K, hW,
    hWc, hexh, fun k => eventually_atTop.mpr ⟨k, fun n hn => (hW hn).trans (hφ'W n)⟩, hK, hKc,
    hKv, hTK, Q, rfl, hQH, hQv, hQm, ?_⟩
  rw [← withLimit_varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q₀ Q]
  exact ⟨transportLimit C₀ e, hC₀c, hC₀s, htimes, hconv⟩

end Varying

end Bamler.MetricFlowPair
