/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairWindowedPrefixExtension
import RicciFlow.Bamler.MetricFlow.PairVaryingAllTimeLimit
/-!
# Journal Theorem 7.7 over varying intervals (W-5, W-6)

Journal Theorem 7.7 (Inventiones 2023, p. 1225; standing assumptions p. 1224; arXiv label
`Thm_compactness_CF_conv_timewise`, l. 4252-4262 of the pinned TeX, proof l. 4615-4700), over
varying intervals `I^i ⊆ (-∞, t_max]` converging to `I^∞` by pointwise eventual membership: the
past may be UNBOUNDED and the top need not be attained (`sup I^i < t_max` allowed), with the
class split `F^{I^∞ ∩ {t_max}}_{I^i}(H, V, b, r)` (see `PairVaryingIncreasingLimit`).

* `exists_varying_timewise_limit_on_compacts` (W-5): the SAME subsequence, limit mean, windows,
  stages and limit pair as the all-times representative
  `exists_varying_alltime_subsequence_limit_with_mean` (W-4), with ONE complete separable
  correspondence, constructed before every test set, realizing convergence on compact
  time-intervals retaining EVERY compact `J ⊆ I^∞` on which the limit mean `D` is continuous.
  Construction: ONE sampler of `I^∞` (P-E's `exists_sampler_of_countable`); for each index ONE
  windowed prefix extension (`exists_isWindowedPrefixExtension`) of a near-optimal comparison on
  the prefix, taken from the stage convergence of W-4; the extensions are star glued
  (`exists_star_correspondence_of_varying_restrictTime`). Uniformity comes from the windowed
  accuracy step `eventually_fDistanceWithin_le_of_isWindowedPrefixExtension`, which applies P-E's
  accuracy lemma unchanged on fixed windows.
* `exists_timewise_limit_of_varying_intervals` (W-6): exactly the reserved contract. Convergence
  is normal and time-wise at every limit time and uniform on every compact continuity set of `D`,
  on compact time-intervals; for a bounded limit interval also over the whole limit domain
  (`ConvergesWithinOnCompacts.convergesWithin_of_bounded`).

Source deviation (as in P-E's fixed-interval core): the test-set condition "`X^∞_J` continuous"
is stated as continuity of the limit mean `D` on `J`; for the whole domain the two agree by
Theorem 4.9 (the time-continuity iff of W-4). The varying-interval uniqueness clause is not
treated here.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- **ONE star correspondence of a varying family, in every time restriction.** Arbitrary actual
correspondences of each original flow with the limit flow, over a common ambient, are glued into
ONE complete separable correspondence of the whole family. It embeds the entire actual limit
domain, and in EVERY time restriction its within-distances are at most those of the same time
restriction of the given pieces, for every retained set.

Source: a copy of P-G's `exists_star_correspondence_of_varying` (`PairVaryingIncreasingLimit`).
Exactly what changed: the inequality is asserted in every time restriction `B ⊆ A`; in the proof
the binary-model and star-gluing ambient embeddings are restricted in time
(`AmbientEmbedding.restrictTime`), as in main's journal Theorem 6.6
(`exists_convergesWithinOnCompacts_increasing`). The original does not follow in one line: the
restriction to `B = A` is not definitionally the correspondence itself (its embedding domains are
intersected with `A`). -/
theorem exists_star_correspondence_of_varying_restrictTime {I : Option ℕ → Set ℝ}
    (V : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (E : ∀ n, MetricFlow.Correspondence.{u, u} (fun b => (V (starIndex n b)).flow) A) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun o => (V o).flow) A,
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.times none = (V none).times ∩ A ∧
      ∀ n (B : Set ℝ) (hB : B ⊆ A) (J : Set ℝ),
        (D.restrictTime hB).fDistanceWithin (some n) none (V (some n)).conjugate
          (V none).conjugate J ≤
        ((E n).restrictTime hB).fDistanceWithin false true (V (some n)).conjugate
          (V none).conjugate J := by
  classical
  choose E' hEt _ hs ha using fun n => (E n).exists_binary_model
  let a n := Classical.choice (ha n)
  let : ∀ n t, SeparableSpace ((E' n).Space t) := hs
  obtain ⟨D, hD, hDs, -, hnone, ⟨e⟩⟩ :=
    MetricFlow.Correspondence.exists_complete_separable_star_gluing
      (F := fun o => (V o).flow) E'
  refine ⟨D, hD, hDs, hnone, fun n B hB J => ?_⟩
  apply MetricFlow.Correspondence.le_fDistanceWithin
  intro r B₀
  let B₁ := (B₀.comapAmbient ((a n).restrictTime hB)
    (fun c t ht => ⟨by rw [hEt n c]; exact ht.1, ht.2⟩)).mapAmbient ((e n).restrictTime hB)
  exact MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
    (AdmissibleComparison.ofReindex (C := D.restrictTime hB) (a := false) (b := true)
      (starIndex n) B₁)

end Bamler.MetricFlowPair

namespace Bamler.MetricFlow.Correspondence

section ExtendAmbient
variable {ι : Type*} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {U A W : Set ℝ}
  {C : Correspondence.{u, u} F U} {i j : ι} {μ : (F i).ConjugateHeatFlow}
  {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}

/-- A comparison in a time restriction of a correspondence is a comparison in the same time
restriction of its ambient enlargement, with the same exceptional set and couplings.

Source: adapted from main's `AdmissibleComparison.extendAmbientWindow` (`CorrespondenceWindow`).
Exactly what changed: the input is a comparison in the time restriction `C.restrictTime hWU`
instead of in `C`, and the output lives in the restriction to the same window `W` instead of
`B ∩ W`. -/
def AdmissibleComparison.extendAmbientRestrict (hUA : U ⊆ A) (hWU : W ⊆ U)
    (D : (C.restrictTime hWU).AdmissibleComparison i j μ ν J r) :
    ((C.extendAmbient hUA).restrictTime (hWU.trans hUA)).AdmissibleComparison i j μ ν J r where
  positive := D.positive
  exceptional := D.exceptional
  measurable_exceptional := D.measurable_exceptional
  exceptional_subset := D.exceptional_subset
  retained := D.retained
  defined := D.defined
  coupling := D.coupling
  isCoupling := D.isCoupling
  volume_le := D.volume_le
  kernel_cost_le s t hst := by
    calc _ = ∫⁻ p, (C.restrictTime hWU).kernelTransportCost i j (D.commonTime s)
          (D.commonTime t) hst p ∂D.coupling t :=
        lintegral_congr fun p => C.extendAmbient_kernelTransportCost hUA i j
          ⟨s, (D.defined s.2).1.1, (D.defined s.2).2.1⟩
          ⟨t, (D.defined t.2).1.1, (D.defined t.2).2.1⟩ hst p
      _ ≤ _ := D.kernel_cost_le s t hst

/-- On a smaller null-measurable window, the restricted ambient enlargement has within-distance
at most that of the restriction of the original correspondence. -/
theorem fDistanceWithin_extendAmbient_restrictTime_le (hUA : U ⊆ A) (hWU : W ⊆ U) {W' K : Set ℝ}
    (hW' : W' ⊆ A) (hW'W : W' ⊆ W) (hm : NullMeasurableSet W' volume) (hKJ : K ⊆ J ∩ W') :
    ((C.extendAmbient hUA).restrictTime hW').fDistanceWithin i j μ ν K ≤
      (C.restrictTime hWU).fDistanceWithin i j μ ν J :=
  le_fDistanceWithin fun _ D => fDistanceWithin_le_of_comparison
    (((D.extendAmbientRestrict hUA hWU).toNestedRestriction (hWU.trans hUA) hW' hW'W
      hm).monoRetained hKJ)

end ExtendAmbient

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence

/-- **Whole-domain convergence over a bounded limit interval.** Convergence on compact
time-intervals retaining a compact set `J` gives Definition 6.1 convergence in the same
correspondence over a BOUNDED interval limit domain: the part of the domain outside a large
compact window containing `J` has small measure and is declared exceptional. This is the
converse of main's `ConvergesWithin.convergesWithinOnCompacts` under boundedness. -/
theorem ConvergesWithinOnCompacts.convergesWithin_of_bounded {I : Option ℕ → Set ℝ}
    {J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) (I none)}
    (h : ConvergesWithinOnCompacts P C J) (hI : (I none).OrdConnected)
    (hbdd : Bornology.IsBounded (I none)) (hJ : IsCompact J) (hJI : J ⊆ I none) :
    ConvergesWithin P C J := by
  rw [convergesWithin_iff]
  refine ⟨by rw [sdiff_self, measure_empty], ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_⟩
  obtain ⟨x, -, hx0, hxε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hx : 0 < x := ENNReal.ofReal_pos.mp hx0
  obtain ⟨a, b, ha, hb, hsub, hcof⟩ := hI.exists_Icc_exhaustion
  -- the windows exhaust the bounded limit domain in measure
  have hvol : Tendsto (fun m => volume (I none \ Icc (a m) (b m))) atTop (𝓝 0) := by
    have hanti : Antitone fun m => I none \ Icc (a m) (b m) := fun m m' hmm' =>
      sdiff_subset_sdiff_right (Icc_subset_Icc (ha hmm') (hb hmm'))
    have hinter : (⋂ m, I none \ Icc (a m) (b m)) = ∅ := by
      ext t
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      by_cases ht : t ∈ I none
      · obtain ⟨m, hm⟩ := (hcof t t (by rw [Icc_self]; exact singleton_subset_iff.mpr ht)).exists
        exact ⟨m, fun h' => h'.2 (hm ⟨le_rfl, le_rfl⟩)⟩
      · exact ⟨0, fun h' => ht h'.1⟩
    have hfin : volume (I none) ≠ ∞ := hbdd.measure_lt_top.ne
    have hlim := tendsto_measure_iInter_atTop
      (fun m => (hI.measurableSet.diff measurableSet_Icc).nullMeasurableSet) hanti
      ⟨0, ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)⟩
    rw [hinter, measure_empty] at hlim
    exact hlim
  -- `J` lies in a window, eventually
  have hJwin : ∀ᶠ m in atTop, J ⊆ Icc (a m) (b m) := by
    rcases J.eq_empty_or_nonempty with hJe | hJne
    · exact Eventually.of_forall fun m => hJe ▸ empty_subset _
    · filter_upwards [hcof _ _ (hI.out (hJI (hJ.sInf_mem hJne)) (hJI (hJ.sSup_mem hJne)))] with
        m hm
      exact fun t ht => hm ⟨csInf_le hJ.bddBelow ht, le_csSup hJ.bddAbove ht⟩
  obtain ⟨m, hmJ, hmv⟩ := (hJwin.and (hvol.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (show 0 < x ^ 2 / 2 by positivity))))).exists
  obtain ⟨-, -, hl⟩ := (convergesWithinOnCompacts_iff P C J).mp h (a m) (b m) (hsub m)
  filter_upwards [hl.eventually_lt_const (ENNReal.ofReal_pos.mpr (show 0 < x / 2 by positivity))]
    with n hn
  obtain ⟨ρ, ⟨B⟩, hρ⟩ := MetricFlow.Correspondence.fDistanceWithin_lt_iff.mp hn
  have hρ' : ρ < x / 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hρ
  have hρpos : 0 < ρ := B.positive
  have hvol' : volume (I none \ (I none ∩ Icc (a m) (b m))) + volume B.exceptional ≤
      ENNReal.ofReal (x ^ 2) := by
    have h1 : volume (I none \ (I none ∩ Icc (a m) (b m))) ≤ ENNReal.ofReal (x ^ 2 / 2) :=
      (measure_mono (show I none \ (I none ∩ Icc (a m) (b m)) ⊆ I none \ Icc (a m) (b m) from
        fun t ht => ⟨ht.1, fun h' => ht.2 ⟨ht.1, h'⟩⟩)).trans hmv.le
    have h2 : volume B.exceptional ≤ ENNReal.ofReal (x ^ 2 / 2) :=
      B.volume_le.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    calc _ ≤ ENNReal.ofReal (x ^ 2 / 2) + ENNReal.ofReal (x ^ 2 / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal (x ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  let B' := B.enlargeAmbientTime inter_subset_left
    (hI.measurableSet.diff (hI.measurableSet.inter measurableSet_Icc)).nullMeasurableSet
    (show ρ ≤ x by linarith) hvol'
  exact (MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
    (B'.monoRetained fun t ht => ⟨ht, hmJ ht⟩)).trans hxε.le

/-- **Time-wise limit over varying intervals, uniform on compact continuity sets (W-5).** Journal
Theorem 7.7 over varying intervals: for ORIGINAL pairs fully defined over intervals
`I n ⊆ Iic T`, `T = sSup Iinf`, converging to the interval `Iinf` (bounded above; the past may be
unbounded and the top need not be attained) by pointwise eventual membership, in
`F^{Iinf ∩ {T}}_{I n}(H, V, b, r)`, and any countable `S ⊆ Iinf`: the SAME data as the all-times
representative `exists_varying_alltime_subsequence_limit_with_mean` (ONE strict subsequence, the
pointwise limit mean `D`, compact windows and continuity stages, and ONE actual limit pair `Q`
with `Q.times = Iinf`, mean exactly `D` and time continuous exactly where `D` is), with ONE
complete separable correspondence of the original subsequence and `Q`, constructed before every
test set, which realizes convergence on compact time-intervals retaining EVERY compact
`J ⊆ Iinf` on which `D` is continuous. -/
theorem exists_varying_timewise_limit_on_compacts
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
        volume (Iinf \ ⋃ k, K k) = 0 ∧ Iinf ⊆ rightLimitClosure (⋃ k, K k) ∧
        ∃ Q : MetricFlowPair.{u} Iinf, Q.times = Iinf ∧
          Q.CompactnessBounds Iinf H V b r ∧ Q.CompactnessBounds ∅ H V b r ∧
          (∀ t, Q.conjugate.variance t ≤
            ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup Iinf - t))) ∧
          (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
          (∀ t : Q.times, Q.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, Q.subset t.2⟩) ∧
          ∃ C : MetricFlow.Correspondence.{u, u}
              (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) Iinf,
            (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
            C.times none = Iinf ∧
            ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
              ConvergesWithinOnCompacts
                (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J := by
  classical
  have hmem' : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n := fun t ht => (hmem t).mp ht
  obtain ⟨φ, hφ, D, hlim, hDb, hDm, hDc, W, K, hW, hWc, hexh, hWev, hKm, hK, hKv, hret, hnull,
      hIC, Q, hQ, hQb, hQe, hQv, hQm, hQc, C₀, hC₀c, hC₀s, hC₀n, hconv₀⟩ :=
    exists_varying_alltime_subsequence_limit_with_mean hI hIinf hbdd hsup hmem hS hSI hr hb P
      hfull hP
  refine ⟨φ, hφ, D, hlim, hDb, hDm, hDc, W, K, hW, hWc, hexh, hWev, hKm, hK, hKv, hret, hnull,
    hIC, Q, hQ, hQb, hQe, hQv, hQm, hQc, ?_⟩
  rcases Iinf.eq_empty_or_nonempty with hIe | hne
  · -- The empty limit interval: every test set is the first (empty) stage.
    refine ⟨C₀, hC₀c, hC₀s, hC₀n, fun J _ hJI _ => ?_⟩
    have hJ : J = K 0 := by
      rw [subset_empty_iff.mp (hJI.trans hIe.subset),
        subset_empty_iff.mp (((hK 0).2.1.trans (hWc 0).2.2).trans hIe.subset)]
    exact hJ ▸ hconv₀ 0
  -- ONE sampler through the retained countable set.
  let S' : Set ℝ := (Iinf ∩ {sSup Iinf}) ∪ (Iinf ∩ range ((↑) : ℚ → ℝ)) ∪
    ((↑) '' {t | ¬ ContinuousAt D t})
  have hS' : S'.Countable :=
    ((((countable_singleton _).mono inter_subset_right).union
      ((countable_range _).mono inter_subset_right))).union (hDc.image _)
  have hS'I : S' ⊆ Iinf := union_subset (union_subset inter_subset_left inter_subset_left)
    (by rintro _ ⟨t, -, rfl⟩; exact t.2)
  obtain ⟨T, hTS, hTmem, hright⟩ := exists_sampler_of_countable hIinf hne hS' hS'I
    (fun _ h => Or.inl (Or.inr h)) (fun _ h => Or.inl (Or.inl h))
  have hdisc (t : Iinf) (ht : ¬ ContinuousAt D t) : t ∈ range T := by
    obtain ⟨j, hj⟩ := hTmem t (Or.inr ⟨t, ht, rfl⟩)
    exact ⟨j, Subtype.ext hj⟩
  -- Each prefix lies in one stage of index at least its length.
  have hstage (N : ℕ) : ∃ k, N ≤ k ∧ samplePrefix T N ⊆ K k := by
    have hfin : ∀ j ∈ Finset.range N, ∃ k, (T j : ℝ) ∈ K k := fun j _ => by
      refine mem_iUnion.mp (hret ?_)
      rcases hTS j with (h | h) | h
      exacts [Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h), Or.inr h]
    choose! kj hkj using hfin
    refine ⟨max N ((Finset.range N).sup kj), le_max_left _ _, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    have hjN : j ∈ Finset.range N := Finset.mem_range.mpr hj
    exact hKm (le_max_of_le_right (Finset.le_sup hjN)) (hkj j hjN)
  choose kS hkS using hstage
  -- A compact window of the limit interval containing each prefix.
  have hwin (N : ℕ) : ∃ α β : ℝ, samplePrefix T N ⊆ Icc α β ∧ Icc α β ⊆ Iinf := by
    have hF : (samplePrefix T (N + 1)).Nonempty := ⟨T 0, 0, Nat.succ_pos N, rfl⟩
    have hFf := samplePrefix_finite T (N + 1)
    refine ⟨sInf (samplePrefix T (N + 1)), sSup (samplePrefix T (N + 1)), ?_,
      hIinf.out (samplePrefix_subset T _ (hF.csInf_mem hFf))
        (samplePrefix_subset T _ (hF.csSup_mem hFf))⟩
    rintro _ ⟨j, hj, rfl⟩
    have hj' : (T j : ℝ) ∈ samplePrefix T (N + 1) := ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    exact ⟨csInf_le hFf.bddBelow hj', le_csSup hFf.bddAbove hj'⟩
  choose α β hαβS hαβ using hwin
  -- For each prefix length, eventually: the stage window lies in the original interval, a
  -- near-optimal old comparison on the prefix, and small prefix mean errors.
  let p : ℕ → ℕ → Prop := fun N n =>
    W (kS N) ⊆ I (φ n) ∧
    (∃ X : MetricFlow.Correspondence.{u, u}
        (fun c => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q (starIndex n c)).flow)
        (samplePrefix T N),
      ∃ ρ : ℝ, ρ < 1 / ((N : ℝ) + 1) ∧ Nonempty (X.AdmissibleComparison false true
        (P (φ n)).conjugate Q.conjugate (samplePrefix T N) ρ)) ∧
    ∀ j < N, |(P (φ n)).meanDistanceAt (T j) - D (T j)| ≤ 1 / ((N : ℝ) + 1)
  have hp (N : ℕ) : ∀ᶠ n in atTop, p N n := by
    have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    obtain ⟨hnull', hev, hl⟩ :=
      (convergesWithinOnCompacts_iff _ _ _).mp (hconv₀ (kS N)) (α N) (β N) (hαβ N)
    have h2 : ∀ᶠ n in atTop, ∀ j ∈ Finset.range N,
        |(P (φ n)).meanDistanceAt (T j) - D (T j)| ≤ 1 / ((N : ℝ) + 1) := by
      rw [Filter.eventually_all_finset]
      intro j _
      filter_upwards [(Metric.tendsto_nhds.mp (hlim (T j))) _ hpos] with n hn
      rw [Real.dist_eq] at hn
      exact hn.le
    filter_upwards [hWev (kS N), hev, hl.eventually_lt_const (ENNReal.ofReal_pos.mpr hpos), h2]
      with n hWn hn hn' hn2
    have hd := (fDistance_restrict_le_fDistanceWithin _ C₀ n hn (hαβ N) hnull').trans_lt hn'
    obtain ⟨C', ρ, ⟨B⟩, hρ⟩ := (fDistance_lt_iff_comparison _ _ _).mp hd
    have hsubK : samplePrefix T N ⊆ K (kS N) ∩ Icc (α N) (β N) :=
      fun x hx => ⟨(hkS N).2 hx, hαβS N hx⟩
    exact ⟨hWn, ⟨(liftRestrictedVarying (K := I ∘ φ) (fun n => P (φ n)) Q n hn (hαβ N)
        C').restrictTime (hαβS N), ρ, (ENNReal.ofReal_lt_ofReal_iff hpos).mp hρ,
      ⟨(liftRestrictedVaryingComparison (K := I ∘ φ) (fun n => P (φ n)) Q n hn (hαβ N) C'
        B).restrictRetained (hαβS N) hsubK⟩⟩, fun j hj => hn2 j (Finset.mem_range.mpr hj)⟩
  obtain ⟨Nseq, hN, hpN⟩ := Filter.exists_diagonal_eventually hp
  -- ONE windowed prefix extension for each index, before every test set and accuracy.
  have hEx (n : ℕ) : ∃ (U : Set ℝ) (E : MetricFlow.Correspondence.{u, u}
      (fun c => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q (starIndex n c)).flow) U),
      U ⊆ Iinf ∧ (p (Nseq n) n →
        IsWindowedPrefixExtension (I := I ∘ φ) (fun n => P (φ n)) Q n T (Nseq n) U
          (1 / ((Nseq n : ℝ) + 1)) E ∧ W (kS (Nseq n)) ∩ sampleHull T (Nseq n) ⊆ U) := by
    by_cases h : p (Nseq n) n
    · obtain ⟨hWI, ⟨X, ρ, hρ, ⟨B⟩⟩, -⟩ := h
      have hSU : samplePrefix T (Nseq n) ⊆ W (kS (Nseq n)) ∩ sampleHull T (Nseq n) :=
        fun x hx => ⟨(hK _).2.1 ((hkS _).2 hx), samplePrefix_subset_sampleHull T _ hx⟩
      obtain ⟨E, hE⟩ := exists_isWindowedPrefixExtension (I := I ∘ φ) (fun n => P (φ n)) Q n T
        (Nseq n) hSU (fun t ht => hfull _ (hWI ht.1))
        (fun t ht => hQ.symm.subset ((hWc _).2.2 ht.1)) (fun t ht => ht.2.2) hρ X B
      exact ⟨_, E, fun t ht => (hWc _).2.2 ht.1, fun _ => ⟨hE, subset_rfl⟩⟩
    · exact ⟨∅,
        { Space := fun _ => PUnit.{u + 1}
          metric := fun _ => inferInstance
          times := fun _ => ∅
          subset_domain := fun _ => empty_subset _
          subset_ambient := fun _ => empty_subset _
          embedding := fun _ t => t.2.elim
          isometry_embedding := fun _ t => t.2.elim },
        empty_subset _, fun h' => absurd h' h⟩
  choose U E hUI hUE using hEx
  -- ONE star correspondence of the ambient enlargements.
  obtain ⟨Cf, hCfc, hCfs, hCfn, hCfle⟩ := exists_star_correspondence_of_varying_restrictTime
    (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) fun n => (E n).extendAmbient (hUI n)
  refine ⟨Cf, hCfc, hCfs, by rw [hCfn]; exact (congrArg (· ∩ Iinf) hQ).trans (inter_self _),
    fun J hJ hJI hDJ => ?_⟩
  -- The hypotheses of the windowed accuracy step.
  have hKv' : ∀ a c : ℝ, Icc a c ⊆ Iinf →
      Tendsto (fun k => volume (Icc a c \ K k)) atTop (𝓝 0) := by
    intro a c hac
    obtain ⟨k₀, hk₀⟩ := hexh a c hac
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKv
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact measure_mono (sdiff_subset_sdiff_left (hk₀.trans (hW hk)))
  have hU' : ∀ (a : ℝ) (j : ℕ), Icc a (T j : ℝ) ⊆ Iinf →
      ∀ᶠ n in atTop, Icc a (T j : ℝ) ⊆ U n := by
    intro a j haj
    obtain ⟨k₀, hk₀⟩ := hexh a (T j) haj
    filter_upwards [hpN, hN.eventually (eventually_ge_atTop k₀), hN.eventually_gt_atTop j] with
      n hpn hkn hjn
    intro t ht
    exact (hUE n hpn).2 ⟨hW (hkn.trans (hkS (Nseq n)).1) (hk₀ ht), haj ht, j, hjn, ht.2⟩
  have hE' : ∀ᶠ n in atTop,
      IsWindowedPrefixExtension (I := I ∘ φ) (fun n => P (φ n)) Q n T (Nseq n) (U n)
        (1 / ((Nseq n : ℝ) + 1)) (E n) ∧
      ∀ j < Nseq n, |(P (φ n)).meanDistanceAt (T j) - D (T j)| ≤ 1 / ((Nseq n : ℝ) + 1) := by
    filter_upwards [hpN] with n hpn
    exact ⟨(hUE n hpn).1, hpn.2.2⟩
  refine (convergesWithinOnCompacts_iff _ _ _).mpr fun a c hac => ⟨?_, ?_, ?_⟩
  · exact measure_mono_null (fun t ht => (ht.2 (hac ht.1)).elim) measure_empty
  · exact hφ.tendsto_atTop.eventually (eventually_subset_of_isCompact hI hmem' isCompact_Icc hac)
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨x, -, hx0, hxε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hx : 0 < x := ENNReal.ofReal_pos.mp hx0
    filter_upwards [eventually_fDistanceWithin_le_of_isWindowedPrefixExtension (I := I ∘ φ)
      (fun n => hI _) hIinf hbdd (fun n => hsup _)
      (fun t ht => hφ.tendsto_atTop.eventually (hmem' t ht)) hr hb (fun n => P (φ n))
      (fun n => hfull _) (fun n => hP _) Q hQ hQb D hlim hQm hDm T hright hdisc K
      (fun k => ⟨(hK k).1, (hK k).2.1.trans (hWc k).2.2, (hK k).2.2⟩) hKv' Nseq hN U hU' E hE'
      hJ hDJ hac (div_pos hx hr)] with n hn
    obtain ⟨h, hn⟩ := hn
    calc _ ≤ (((E n).extendAmbient (hUI n)).restrictTime
          (inter_subset_left : Iinf ∩ Icc a c ⊆ Iinf)).fDistanceWithin false true
          (P (φ n)).conjugate Q.conjugate (J ∩ Icc a c) := hCfle n _ _ _
      _ ≤ ((E n).restrictTime h).fDistanceWithin false true (P (φ n)).conjugate Q.conjugate
          (J ∩ Icc a c) :=
        fDistanceWithin_extendAmbient_restrictTime_le (hUI n) h inter_subset_left
          inter_subset_right (hIinf.measurableSet.inter measurableSet_Icc).nullMeasurableSet
          fun t ht => ⟨ht, hac ht.2, ht.2⟩
      _ ≤ ENNReal.ofReal (x / r * r) := hn
      _ = ENNReal.ofReal x := by rw [div_mul_cancel₀ _ hr.ne']
      _ ≤ ε := hxε.le

/-- **Journal Theorem 7.7 over varying intervals (reserved contract, W-6).** Let the intervals
`I n ⊆ Iic T`, `T = sSup Iinf`, converge to the interval `Iinf` (bounded above; the past may be
UNBOUNDED and the top need not be attained) by pointwise eventual membership, and let the
ORIGINAL pairs `P n` be fully defined over `I n`, in `F^{Iinf ∩ {T}}_{I n}(H, V, b, r)`. Then after
passing to ONE subsequence there are an actual limit pair `Q` over `Iinf`, fully defined there,
in the fixed class and in the printed class `F_{Iinf}(H, V, b, r)`, with mean `D`, and ONE complete
separable correspondence of the ORIGINAL flows and `Q`, embedding all of `Iinf` for the limit. In
it the convergence holds on compact time-intervals: normally, time-wise at EVERY limit time, and
uniformly over EVERY compact `J ⊆ Iinf` on which `D` is continuous; if `Iinf` is bounded below, the
same holds in the whole-domain sense of Definition 6.1. -/
theorem exists_timewise_limit_of_varying_intervals
    {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t, t ∈ Iinf ↔ ∀ᶠ n in atTop, t ∈ I n)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ Q : MetricFlowPair.{u} Iinf, Q.times = Iinf ∧
      Q.CompactnessBounds Iinf H V b r ∧ Q.CompactnessBounds ∅ H V b r ∧
    ∃ D : Iinf → ℝ, (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
    ∃ C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) Iinf,
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
      C.times none = Iinf ∧
      ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
      (∀ t ∈ Iinf,
        ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {t}) ∧
      (∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
        ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) ∧
      (BddBelow Iinf →
        ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
        (∀ t ∈ Iinf,
          ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {t}) ∧
        ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf → ContinuousOn D {t | (t : ℝ) ∈ J} →
          ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) := by
  obtain ⟨φ, hφ, D, -, -, -, -, W, K, -, -, -, -, -, -, -, -, -, -, Q, hQ, hQb, hQe, -, hQm, -,
      C, hCc, hCs, hCn, hconv⟩ :=
    exists_varying_timewise_limit_on_compacts hI hIinf hbdd hsup hmem countable_empty
      (empty_subset _) hr hb P hfull hP
  have h0 := hconv ∅ isCompact_empty (empty_subset _)
    (continuousOn_setOf_coe_mem_of_subsingleton D subsingleton_empty)
  have h1 (t : ℝ) (ht : t ∈ Iinf) := hconv {t} isCompact_singleton (singleton_subset_iff.mpr ht)
    (continuousOn_setOf_coe_mem_of_subsingleton D subsingleton_singleton)
  refine ⟨φ, hφ, Q, hQ, hQb, hQe, D, hQm, C, hCc, hCs, hCn, h0, h1, hconv, fun hbelow => ?_⟩
  have hB : Bornology.IsBounded Iinf := isBounded_iff_bddBelow_bddAbove.mpr ⟨hbelow, hbdd⟩
  exact ⟨h0.convergesWithin_of_bounded hIinf hB isCompact_empty (empty_subset _),
    fun t ht => (h1 t ht).convergesWithin_of_bounded hIinf hB isCompact_singleton
      (singleton_subset_iff.mpr ht),
    fun J hJ hJI hDJ => (hconv J hJ hJI hDJ).convergesWithin_of_bounded hIinf hB hJ hJI⟩

end Bamler.MetricFlowPair
