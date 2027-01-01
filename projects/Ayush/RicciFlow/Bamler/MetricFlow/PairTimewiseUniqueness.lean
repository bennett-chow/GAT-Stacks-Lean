/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairTimewiseInsert
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminal
import RicciFlow.Bamler.MetricFlow.FlowIsometryExtension
import RicciFlow.Bamler.MetricFlow.TimeContinuityCountable
import RicciFlow.Bamler.MetricFlow.PairRestrictedTimeContinuity
/-!
# Uniqueness of time-wise limits on every time

Journal Theorem 7.7 (Inventiones 2023, p. 1225; arXiv label `Thm_compactness_CF_conv_timewise`,
uniqueness part of the proof after line 4670) asserts that the time-wise limit is unique up to
isometry. Here: if the same actual pairs converge on compact time-intervals, over an interval
limit domain, to two limits `P none` and `Q`, within two possibly different correspondences, and
BOTH convergences are time-wise at EVERY limit time, then ONE actual almost-always isometry of
pairs, preserving every backward kernel and every distinguished probability, is defined at
EVERY time of the limit interval (`ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise`). In
particular both limits are defined at every time. Only H-concentration is assumed; full support
is part of a metric flow pair, and no variance, mean or continuity hypothesis is needed.

Route (the source's argument with the gluing made explicit):

* time-wise convergence at each time of a finite set `F` is convergence retaining `F`
  (`ConvergesWithinOnCompacts.of_finite`, module `PairTimewiseInsert`); so on each window of an
  `Icc` exhaustion the two limits have zero intrinsic distance retaining `F`, by the intrinsic
  triangle inequality as in journal Lemma 6.4;
* a countable set `S` containing every rational time, the retained supremum and every
  discontinuity time of BOTH limits (countable by journal Corollary 4.11 under full support,
  `countable_not_isTimeContinuousAt`) is enumerated once; ONE sequence of window comparisons
  retains the first `m` samples on the `m`-th window, so every time of `S` is eventually good,
  and the graph-limit engine `exists_flow_isometry_of_vanishing_window_comparisons` gives ONE
  probability-preserving flow isometry over `S`. This replaces the source's successive
  subsequences and overlap characterization (memo Risk 5): no per-time isometries are glued;
* every other time is a common time-continuity point and a right limit of `S`, so journal
  Theorem 4.17 (`existsUnique_flowIsometryOver_of_futureContinuous`) extends the isometry to the
  whole interval, and the reproduction formula carries the distinguished probabilities to the new
  times (`exists_aeIsometry_of_flowIsometry_of_rightDense`, Theorem 4.17 for pairs).

There is no top-time obstruction (contrast journal Theorem 7.6): a retained supremum is in `S`,
because both competitors converge time-wise there.

Corollaries: the whole-domain form `ConvergesWithin.isAEIsometricOn_of_timewise` (sources on a
common ambient), and the uniqueness clause of journal Theorem 7.7 on a fixed finite interval for
the limit of `exists_timewise_limit_of_full_bounds`
(`exists_timewise_limit_of_full_bounds_unique`): every H-concentrated pair to which the same
subsequence converges time-wise at every time, within any correspondence, is isometric to the
constructed limit at EVERY time.

The window-correspondence conversion is the public `ofRestrictBinary` of `PairSingletonTerminal`
(with `ofRestrictBinaryComparison`), which replaced private copies here and in
`PairConvergenceUniqueness` and `PairFutureContinuousUniqueness`.
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow
universe u v w
variable {I : Set ℝ}

/-- The intrinsic support of every actual slice of a metric flow pair is the whole slice: before
a later actual time it is the support of the full-support distinguished probability, and at a
greatest time it is the whole slice by convention. -/
theorem sliceSupport_eq_univ (P : MetricFlowPair.{u} I) (t : P.times) :
    P.flow.sliceSupport t = univ := by
  by_cases h : ∃ T : P.times, t < T
  · obtain ⟨T, hT⟩ := h
    rw [← P.conjugate.support_eq_sliceSupport P.flow t T hT]
    exact P.fullSupport t
  · push Not at h
    exact sliceSupport_eq_univ_of_greatest P.flow t h

/-- Journal Corollary 4.11 for an actual H-concentrated pair: its flow is time continuous at all
but countably many actual times. -/
theorem countable_not_isTimeContinuousAt (P : MetricFlowPair.{u} I) {H : NNReal}
    (hH : P.flow.IsHConcentrated H) :
    {t : P.times | ¬ P.flow.IsTimeContinuousAt t}.Countable :=
  P.flow.countable_not_isTimeContinuousAt_of_fullSupport hH P.sliceSupport_eq_univ

/-- Kernel pushforward of a mixture: if a slice map at `s` carries every backward kernel from `T`
to the kernel of the image point, and the map at `T` carries the distinguished probability at
`T`, then the map at `s` carries the reproduced distinguished probability at `s`. -/
theorem map_conjugate_probability_of_map_kernel {J K : Set ℝ} {F : MetricFlow.{u} J}
    {G : MetricFlow.{u} K} (μ : F.ConjugateHeatFlow) (ν : G.ConjugateHeatFlow)
    (s T : J) (s' T' : K) (hsT : s ≤ T) (hsT' : s' ≤ T')
    (es : F.Slice s ≃ᵢ G.Slice s') (eT : F.Slice T ≃ᵢ G.Slice T')
    (hker : ∀ x, (F.kernel s T hsT x).map es = G.kernel s' T' hsT' (eT x))
    (hT : (μ.probability T : Measure (F.Slice T)).map eT = ν.probability T') :
    (μ.probability s : Measure (F.Slice s)).map es = ν.probability s' := by
  rw [μ.reproduction s T hsT, ν.reproduction s' T' hsT',
    Measure.map_comp _ _ es.continuous.measurable, ← hT]
  ext A hA
  rw [Measure.bind_apply hA (Kernel.aemeasurable _), Measure.bind_apply hA (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hA) eT.continuous.measurable]
  refine lintegral_congr fun x => ?_
  rw [Kernel.map_apply _ es.continuous.measurable, hker x]

/-- **Journal Theorem 4.17 for pairs.** Let `S ⊆ L` with `L` inside both actual domains, every
time of `L` a right limit of `S`, and `L` conull in both actual domains. A flow isometry over `S`
preserving the distinguished probabilities extends to an actual almost-always isometry of the
pairs defined at EVERY time of `L`, provided both flows are H-concentrated and future continuous
at every time of `L \ S`. Its kernel maps are the unique Theorem 4.17 extension. -/
theorem exists_aeIsometry_of_flowIsometry_of_rightDense {J : Set ℝ}
    (P : MetricFlowPair.{u} I) (Q : MetricFlowPair.{u} J) {HP HQ : NNReal}
    (hP : P.flow.IsHConcentrated HP) (hQ : Q.flow.IsHConcentrated HQ)
    {S L : Set ℝ} (hSL : S ⊆ L) (hLP : L ⊆ P.times) (hLQ : L ⊆ Q.times)
    (hLR : L ⊆ rightLimitClosure S)
    (hnP : volume (P.times \ L) = 0) (hnQ : volume (Q.times \ L) = 0)
    (hcP : ∀ (t : ℝ) (ht : t ∈ L), t ∉ S → P.flow.IsFutureContinuousAt ⟨t, hLP ht⟩)
    (hcQ : ∀ (t : ℝ) (ht : t ∈ L), t ∉ S → Q.flow.IsFutureContinuousAt ⟨t, hLQ ht⟩)
    (f : FlowIsometry (P.flow.restrict (hSL.trans hLP)) (Q.flow.restrict (hSL.trans hLQ)))
    (hf : ∀ t : S, (P.conjugate.probability ⟨t, hLP (hSL t.2)⟩ :
        Measure (P.flow.Slice ⟨t, hLP (hSL t.2)⟩)).map (f.slice t) =
      (Q.conjugate.probability ⟨t, hLQ (hSL t.2)⟩ :
        Measure (Q.flow.Slice ⟨t, hLQ (hSL t.2)⟩))) :
    P.IsAEIsometricOn Q L := by
  classical
  have hfuture (t : L) (ht : (t : ℝ) ∉ S) : ∃ T : S, (t : ℝ) < T := by
    obtain ⟨T, hTS, htT, -⟩ := mem_rightLimitClosure_iff.mp (hLR t.2) 1 one_pos
    exact ⟨⟨T, hTS⟩, lt_of_le_of_ne htT fun h => ht (h ▸ hTS)⟩
  obtain ⟨ψ, hψ, -⟩ := existsUnique_flowIsometryOver_of_futureContinuous
    (P.flow.restrict (hSL.trans hLP)) P.flow Q.flow hP hQ hSL hLP hLQ hLR
    (FlowIsometry.refl _) f (fun t ht => hcP t t.2 ht) (fun t ht => hcQ t t.2 ht)
    (fun t _ => P.sliceSupport_eq_univ _) (fun t _ => Q.sliceSupport_eq_univ _)
    (fun t ht => by
      obtain ⟨T, hT⟩ := hfuture t ht
      exact ⟨T, hT, P.nonempty_slice _⟩)
  have hold (T : S) : ⇑(ψ.slice ⟨T, hSL T.2⟩) = ⇑(f.slice T) := funext fun w => hψ T w
  have hprobS (T : S) : (P.conjugate.probability ⟨T, hLP (hSL T.2)⟩ :
      Measure (P.flow.Slice ⟨T, hLP (hSL T.2)⟩)).map (ψ.slice ⟨T, hSL T.2⟩) =
      (Q.conjugate.probability ⟨T, hLQ (hSL T.2)⟩ :
        Measure (Q.flow.Slice ⟨T, hLQ (hSL T.2)⟩)) := by
    rw [hold T]
    exact hf T
  have hprob (t : L) : (P.conjugate.probability ⟨t, hLP t.2⟩ :
      Measure (P.flow.Slice ⟨t, hLP t.2⟩)).map (ψ.slice t) =
      (Q.conjugate.probability ⟨t, hLQ t.2⟩ : Measure (Q.flow.Slice ⟨t, hLQ t.2⟩)) := by
    by_cases ht : (t : ℝ) ∈ S
    · exact hprobS ⟨t, ht⟩
    · obtain ⟨T, hT⟩ := hfuture t ht
      let T' : L := ⟨T, hSL T.2⟩
      exact map_conjugate_probability_of_map_kernel P.conjugate Q.conjugate
        ⟨t, hLP t.2⟩ ⟨T, hLP T'.2⟩ ⟨t, hLQ t.2⟩ ⟨T, hLQ T'.2⟩ hT.le hT.le
        (ψ.slice t) (ψ.slice T') (fun x => ψ.map_kernel t T' hT.le x) (hprobS T)
  let e : P.AEIsometry Q :=
    { times := L
      subset_left := hLP
      subset_right := hLQ
      null_left := hnP
      null_right := hnQ
      iso := ψ
      map_probability := hprob }
  exact ⟨e, subset_rfl⟩

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v w
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}

/-- Time-wise convergence on compact time-intervals at a limit-domain time embeds that time for
the limit, so it is an actual time of the limit pair. -/
theorem ConvergesWithinOnCompacts.mem_times {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {t : ℝ}
    (h : ConvergesWithinOnCompacts P C {t}) (ht : t ∈ I none) : t ∈ (P none).times := by
  obtain ⟨-, hev, -⟩ := h t t (by rw [Icc_self]; exact singleton_subset_iff.mpr ht)
  obtain ⟨n, hn⟩ := hev.exists
  exact C.subset_domain none (hn.2 ⟨rfl, left_mem_Icc.mpr le_rfl⟩).2

/-- Two limits on compact time-intervals of the same actual sources, both retaining `J`, have zero
intrinsic distance on every compact window of the limit domain, retaining the window part of
`J` (the window step of journal Lemma 6.4). -/
theorem ConvergesWithinOnCompacts.fDistance_restrict_eq_zero {P : ∀ o, MetricFlowPair.{u} (I o)}
    {Q : MetricFlowPair.{u} (I none)} {A₁ A₂ : Set ℝ}
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A₁}
    {C₂ : MetricFlow.Correspondence.{u, w} (fun o => (withLimit P Q o).flow) A₂}
    (h₁ : ConvergesWithinOnCompacts P C₁ J) (h₂ : ConvergesWithinOnCompacts (withLimit P Q) C₂ J)
    {a b : ℝ} (hab : Icc a b ⊆ I none) :
    fDistance ((P none).restrict hab) (Q.restrict hab) (J ∩ Icc a b) = 0 := by
  obtain ⟨hn₁, hev₁, hl₁⟩ := h₁ a b hab
  obtain ⟨hn₂, -, hl₂⟩ := h₂ a b hab
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (by simpa using hl₁.add hl₂)
  filter_upwards [hev₁] with n hn
  calc fDistance ((P none).restrict hab) (Q.restrict hab) (J ∩ Icc a b)
      ≤ fDistance ((P none).restrict hab) ((P (some n)).restrict hn.1) (J ∩ Icc a b) +
        fDistance ((P (some n)).restrict hn.1) (Q.restrict hab) (J ∩ Icc a b) :=
      fDistance_triangle _ _ _ _
    _ ≤ _ := by
      rw [fDistance_comm ((P none).restrict hab)]
      exact add_le_add (fDistance_restrict_le_fDistanceWithin P C₁ n hn.1 hab hn₁)
        (fDistance_restrict_le_fDistanceWithin (withLimit P Q) C₂ n hn.1 hab hn₂)

/-- **Uniqueness of time-wise limits at every time (journal Theorem 7.7, uniqueness clause).**
Let the same actual H-concentrated source pairs converge on compact time-intervals, over an
interval limit domain, to the H-concentrated limits `P none` (within `C₁`) and `Q` (within `C₂`),
and let BOTH convergences be time-wise at EVERY limit time. Then ONE actual almost-always isometry
of the two limit pairs, preserving every ordered backward kernel and every distinguished
probability, is defined at EVERY time of the limit interval. No variance, mean or continuity
hypothesis is used. -/
theorem ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise
    {P : ∀ o, MetricFlowPair.{u} (I o)} {Q : MetricFlowPair.{u} (I none)} {A₁ A₂ : Set ℝ}
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A₁}
    {C₂ : MetricFlow.Correspondence.{u, w} (fun o => (withLimit P Q o).flow) A₂} {H : NNReal}
    (hI : (I none).OrdConnected) (hP : ∀ o, (P o).flow.IsHConcentrated H)
    (hQ : Q.flow.IsHConcentrated H)
    (h₁ : ∀ t ∈ I none, ConvergesWithinOnCompacts P C₁ {t})
    (h₂ : ∀ t ∈ I none, ConvergesWithinOnCompacts (withLimit P Q) C₂ {t}) :
    (P none).IsAEIsometricOn Q (I none) := by
  classical
  have hPQ : ∀ o, (withLimit P Q o).flow.IsHConcentrated H
    | some n => hP (some n)
    | none => hQ
  have hPt : I none ⊆ (P none).times := fun t ht => (h₁ t ht).mem_times ht
  have hQt : I none ⊆ Q.times := fun t ht => (h₂ t ht).mem_times ht
  have hnP : volume ((P none).times \ I none) = 0 := by
    rw [Set.sdiff_eq_empty.mpr (P none).subset, measure_empty]
  have hnQ : volume (Q.times \ I none) = 0 := by
    rw [Set.sdiff_eq_empty.mpr Q.subset, measure_empty]
  rcases (I none).eq_empty_or_nonempty with hempty | ⟨t₀, ht₀⟩
  · -- the empty limit domain: the empty isometry
    have hP0 : (P none).times = ∅ := subset_empty_iff.mp (hempty ▸ (P none).subset)
    have hQ0 : Q.times = ∅ := subset_empty_iff.mp (hempty ▸ Q.subset)
    let e : (P none).AEIsometry Q :=
      { times := ∅
        subset_left := empty_subset _
        subset_right := empty_subset _
        null_left := by rw [hP0, Set.sdiff_self, measure_empty]
        null_right := by rw [hQ0, Set.sdiff_self, measure_empty]
        iso := ⟨fun t => absurd t.2 (notMem_empty _), fun s => absurd s.2 (notMem_empty _)⟩
        map_probability := fun t => absurd t.2 (notMem_empty _) }
    exact ⟨e, fun t ht => absurd (hempty ▸ ht) (notMem_empty t)⟩
  -- time-wise convergence at the times of any finite set retains all of them
  have hF₁ (F : Set ℝ) (hF : F.Finite) (hFI : F ⊆ I none) : ConvergesWithinOnCompacts P C₁ F :=
    ConvergesWithinOnCompacts.of_finite hP hF ((h₁ t₀ ht₀).mono (empty_subset _))
      fun t ht => h₁ t (hFI ht)
  have hF₂ (F : Set ℝ) (hF : F.Finite) (hFI : F ⊆ I none) :
      ConvergesWithinOnCompacts (withLimit P Q) C₂ F :=
    ConvergesWithinOnCompacts.of_finite hPQ hF ((h₂ t₀ ht₀).mono (empty_subset _))
      fun t ht => h₂ t (hFI ht)
  -- one countable right-dense set retaining every discontinuity time of both limits
  let D₁ : Set ℝ := Subtype.val '' {t : (P none).times | ¬ (P none).flow.IsTimeContinuousAt t}
  let D₂ : Set ℝ := Subtype.val '' {t : Q.times | ¬ Q.flow.IsTimeContinuousAt t}
  let S : Set ℝ := (I none ∩ range ((↑) : ℚ → ℝ)) ∪ (I none ∩ {sSup (I none)}) ∪ D₁ ∪ D₂
  have hSc : S.Countable :=
    ((((countable_range _).mono inter_subset_right).union
      ((countable_singleton _).mono inter_subset_right)).union
      (((P none).countable_not_isTimeContinuousAt (hP none)).image _)).union
      ((Q.countable_not_isTimeContinuousAt hQ).image _)
  have hSI : S ⊆ I none := by
    rintro t (((h | h) | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩)
    exacts [h.1, h.1, (P none).subset x.2, Q.subset x.2]
  obtain ⟨T, hTS, hTsurj, hTright⟩ := exists_sampler_of_countable hI ⟨t₀, ht₀⟩ hSc hSI
    (fun t ht => Or.inl (Or.inl (Or.inl ht))) (fun t ht => Or.inl (Or.inl (Or.inr ht)))
  have hLR : I none ⊆ rightLimitClosure S := by
    intro t ht
    refine mem_rightLimitClosure_iff.mpr fun ε hε => ?_
    obtain ⟨j, hj, hjε⟩ := hTright ⟨t, ht⟩ ε hε
    exact ⟨T j, hTS j, hj, hjε⟩
  -- one sequence of window comparisons retaining the first samples
  obtain ⟨a, b, -, -, hsub, hcof⟩ := hI.exists_Icc_exhaustion
  let K (m : ℕ) : Set ℝ := Icc (a m) (b m)
  let Fm (m : ℕ) : Set ℝ := (fun j => (T j : ℝ)) '' Iio m
  have hFm (m : ℕ) : (Fm m).Finite := (finite_Iio m).image _
  have hFmI (m : ℕ) : Fm m ⊆ I none := by
    rintro _ ⟨j, -, rfl⟩
    exact (T j).2
  have hzero (m : ℕ) : fDistance ((P none).restrict (hsub m)) (Q.restrict (hsub m))
      (Fm m ∩ K m) = 0 :=
    (hF₁ (Fm m) (hFm m) (hFmI m)).fDistance_restrict_eq_zero (hF₂ (Fm m) (hFm m) (hFmI m))
      (hsub m)
  let r (m : ℕ) : ℝ := (1 / 2) ^ m
  have hr (m : ℕ) : 0 < r m := pow_pos (by norm_num) m
  have hex (m : ℕ) := exists_comparison_of_fDistance_eq_zero _ _ (hzero m) (hr m)
  choose Cm hBm using hex
  let B₀ (m : ℕ) := ofRestrictBinaryComparison (hsub m) (Classical.choice (hBm m))
  let C' (m : ℕ) := ofRestrictBinary (hsub m) (Cm m)
  let B' (m : ℕ) := (B₀ m).monoRetained (empty_subset _)
  have hrz : Tendsto (fun m => ENNReal.ofReal (r m)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))
  have hSPQ : S ⊆ (P none).times ∩ Q.times := fun t ht => ⟨hPt (hSI ht), hQt (hSI ht)⟩
  have hgood : ∀ t ∈ S, ∀ᶠ m in atTop, t ∈ K m \ (B' m).exceptional := by
    intro t ht
    obtain ⟨j, hj⟩ := hTsurj t ht
    filter_upwards [hcof t t (by rw [Icc_self]; exact singleton_subset_iff.mpr (hSI ht)),
      eventually_gt_atTop j] with m hm hjm
    have htm : t ∈ K m := hm (left_mem_Icc.mpr le_rfl)
    exact (B₀ m).retained ⟨⟨j, hjm, hj⟩, htm⟩
  obtain ⟨f, hf⟩ := exists_flow_isometry_of_vanishing_window_comparisons (P none) Q K C' B' hrz
    S hSPQ hgood
  -- every other time is a common continuity time: extend by journal Theorem 4.17
  have hcP (t : ℝ) (ht : t ∈ I none) (htS : t ∉ S) :
      (P none).flow.IsFutureContinuousAt ⟨t, hPt ht⟩ := by
    refine IsTimeContinuousAt.future _ _ ?_
    by_contra hc
    exact htS (Or.inl (Or.inr ⟨⟨t, hPt ht⟩, hc, rfl⟩))
  have hcQ (t : ℝ) (ht : t ∈ I none) (htS : t ∉ S) :
      Q.flow.IsFutureContinuousAt ⟨t, hQt ht⟩ := by
    refine IsTimeContinuousAt.future _ _ ?_
    by_contra hc
    exact htS (Or.inr ⟨⟨t, hQt ht⟩, hc, rfl⟩)
  exact exists_aeIsometry_of_flowIsometry_of_rightDense (P none) Q (hP none) hQ hSI hPt hQt hLR
    hnP hnQ hcP hcQ f fun t => congrArg
      (fun m : ProbabilityMeasure (Q.flow.Slice ⟨t, (hSPQ t.2).2⟩) =>
        (m : Measure (Q.flow.Slice ⟨t, (hSPQ t.2).2⟩))) (hf t)

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v w

/-- Replacing the limit of a sequence family by a second limit gives the sequence family of the
second limit. -/
theorem withLimit_sequenceFamily {A : Set ℝ} (P : ℕ → MetricFlowPair.{u} A)
    (Q Q' : MetricFlowPair.{u} A) :
    withLimit (sequenceFamily P Q) Q' = sequenceFamily P Q' := by
  funext o
  cases o <;> rfl

/-- **Uniqueness of time-wise limits on a common ambient domain.** If the same actual
H-concentrated pairs over an interval converge, within two possibly different correspondences,
to H-concentrated limits `Q` and `Q'`, time-wise at EVERY time of the interval, then ONE actual
almost-always isometry of `Q` and `Q'`, preserving every backward kernel and every distinguished
probability, is defined at EVERY time of the interval. -/
theorem ConvergesWithin.isAEIsometricOn_of_timewise {A A₁ A₂ : Set ℝ} {H : NNReal}
    (hA : A.OrdConnected) {P : ℕ → MetricFlowPair.{u} A} {Q Q' : MetricFlowPair.{u} A}
    (hP : ∀ n, (P n).flow.IsHConcentrated H) (hQ : Q.flow.IsHConcentrated H)
    (hQ' : Q'.flow.IsHConcentrated H)
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (sequenceFamily P Q o).flow) A₁}
    {C₂ : MetricFlow.Correspondence.{u, w} (fun o => (sequenceFamily P Q' o).flow) A₂}
    (h₁ : ∀ t ∈ A, ConvergesWithin (sequenceFamily P Q) C₁ {t})
    (h₂ : ∀ t ∈ A, ConvergesWithin (sequenceFamily P Q') C₂ {t}) :
    Q.IsAEIsometricOn Q' A := by
  have hincl : ∀ a b : ℝ, Icc a b ⊆ A → ∀ᶠ _n : ℕ in atTop, Icc a b ⊆ A :=
    fun _ _ h => Eventually.of_forall fun _ => h
  have hfam : ∀ o, (sequenceFamily P Q o).flow.IsHConcentrated H
    | some n => hP n
    | none => hQ
  revert C₂ h₂
  rw [← withLimit_sequenceFamily P Q Q']
  intro C₂ h₂
  exact ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise (I := fun _ => A)
    (P := sequenceFamily P Q) hA hfam hQ'
    (fun t ht => (h₁ t ht).convergesWithinOnCompacts hincl)
    (fun t ht => (h₂ t ht).convergesWithinOnCompacts hincl)

/-- **Journal Theorem 7.7 on a fixed finite interval, with uniqueness.** Under the hypotheses of
the fixed-interval headline there are ONE strict subsequence, the pointwise limit `D` of the
original means, an actual limit pair `Q` defined at every time with the exact Definition 7.1
bounds and mean exactly `D`, and ONE complete separable correspondence realizing convergence
retaining every compact `J ⊆ Q.times` for which the RESTRICTED limit flow is time continuous (in
particular time-wise at every time). The limit is unique up to actual isometry AT EVERY TIME:
every H-concentrated pair `Q'` to which the same subsequence converges time-wise at every time of
`I`, within ANY correspondence, is isometric to `Q` by ONE actual almost-always isometry of pairs
defined at every time of `I`, preserving every backward kernel and distinguished probability. -/
theorem exists_timewise_limit_of_full_bounds_unique
    {I S : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞)
    (hS : S.Countable) (hSI : S ⊆ I) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => (P (φ n)).conjugate.meanDistance
        ⟨t, (hP (φ n)).fully t.2⟩) atTop (𝓝 (D t))) ∧
      ∃ Q : MetricFlowPair.{u} I, Q.times = I ∧ Q.CompactnessBounds I H V b r ∧
        (∀ t, Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
        ∃ C : MetricFlow.Correspondence.{u, u}
          (fun o => (sequenceFamily (P ∘ φ) Q o).flow) I,
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
          (∀ n, C.times (some n) = (P (φ n)).times) ∧ C.times none = I ∧
          (∀ J : Set ℝ, IsCompact J → ∀ hJ : J ⊆ Q.times,
            (Q.flow.restrict hJ).IsTimeContinuous →
            ConvergesWithin (sequenceFamily (P ∘ φ) Q) C J) ∧
          ∀ (Q' : MetricFlowPair.{u} I) (A' : Set ℝ)
            (C' : MetricFlow.Correspondence.{u, w}
              (fun o => (sequenceFamily (P ∘ φ) Q' o).flow) A'),
            Q'.flow.IsHConcentrated H →
            (∀ t ∈ I, ConvergesWithin (sequenceFamily (P ∘ φ) Q') C' {t}) →
            Q.IsAEIsometricOn Q' I := by
  obtain ⟨φ, hφ, D, hlim, Q, hQ, hQb, hQm, -, C, hCc, hCs, hCt, hCn, hconv⟩ :=
    exists_timewise_limit_of_full_bounds_restrict hI hbounded hvol hS hSI hr hb P hP
  have htw (t : ℝ) (ht : t ∈ I) : ConvergesWithin (sequenceFamily (P ∘ φ) Q) C {t} := by
    have htQ : {t} ⊆ Q.times := singleton_subset_iff.mpr (by rw [hQ]; exact ht)
    exact hconv {t} isCompact_singleton htQ
      (Q.flow.isTimeContinuous_restrict_of_finite htQ (finite_singleton t))
  refine ⟨φ, hφ, D, hlim, Q, hQ, hQb, hQm, C, hCc, hCs, hCt, hCn, hconv,
    fun Q' A' C' hQ' h' => ?_⟩
  exact ConvergesWithin.isAEIsometricOn_of_timewise hI (fun n => (hP (φ n)).concentrated)
    hQb.concentrated hQ' htw h'

end Bamler.MetricFlowPair
