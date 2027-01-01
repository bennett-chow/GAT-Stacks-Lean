/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairFutureContinuousLimit
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminal
/-!
# Uniqueness of the future-continuous limit (corrected journal Theorem 7.6, uniqueness)

Journal Theorem 7.6 (Inventiones 2023, p. 1225; arXiv label `Thm_compactness_CF_conv_fut_cont`,
lines 4237-4250 of the pinned TeX; the proof at line 4696 says "the uniqueness statement follows
using Theorem 4.17") asserts that the future-continuous limit is unique up to isometry. As
printed this is false at a discontinuous `t_max ∈ I^∞` (a doubled top slice), because the printed
time-wise clause asks nothing there. The error was proved in Lean by P-D and re-derived by R-D
(the project notes,
section B, claim 1). In R-D's corrected contract the time-wise clause is indexed by the
continuity times of the limiting MEAN together with `t_max ∈ I^∞`, and uniqueness then holds up
to flow-pair isometry over the WHOLE interval. This module proves it.

* `Set.OrdConnected.exists_countable_subset_rightLimitClosure`: a co-countable part of an
  interval retaining an attained supremum contains a countable set whose right-limit closure is
  the whole interval.
* `ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_of_rightDense` (core): two limits on
  compact time-intervals of the same sources, fully defined over an interval, with time-wise
  convergence of BOTH at every time of a countable set `S` whose right-limit closure contains
  the interval, and both limits future continuous off `S`, are isometric over the whole interval.
* `ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_on`: the same with `S` replaced by any
  co-countable `T` retaining an attained supremum, with future continuity only required off `T`.
  P-F's headline `ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise` (module
  `PairTimewiseUniqueness`) is the case `T = I none`, where full definition of both limits
  follows from the convergence itself and no continuity is required.
* `exists_futureContinuous_limit_of_full_bounds_unique`: the fixed-interval corrected
  Theorem 7.6 with uniqueness. Every H-concentrated future-continuous competitor fully defined
  on `I`, to which the same subsequence converges on compact time-intervals, within ANY
  correspondence, time-wise at every continuity time of `D` and at an attained supremum, is
  isometric to the constructed limit by ONE actual almost-always isometry of pairs defined at
  EVERY time of `I`. The competitor hypothesis is the weaker compact-interval form.

Route (P-F's argument with a smaller set of retained times). The retained set `S` consists of a
countable right-dense part of `T`, an attained supremum, and the time-discontinuities in `T` of
both limits; these are countable by journal Corollary 4.11 under full support
(`countable_not_isTimeContinuousAt`). Time-wise convergence at finitely many times retains all
of them (`ConvergesWithinOnCompacts.of_finite`). One enumeration of `S` and one sequence of window
comparisons retaining its prefixes give ONE probability-preserving flow isometry over `S`
(`exists_flow_isometry_of_vanishing_window_comparisons`). Every other time of the interval is a
future-continuity time of both limits and a right limit of `S`, so Theorem 4.17 for pairs
(`exists_aeIsometry_of_flowIsometry_of_rightDense`) extends it to the whole interval. Future
continuity of the competitor is used ONLY off `T`; in the fixed-interval application `T` misses
only discontinuity times of `D` other than an attained supremum.

The window-correspondence conversion is the public `ofRestrictBinary` of `PairSingletonTerminal`
(with `ofRestrictBinaryComparison`).

The doubled-top and collapse examples showing that the correction is needed are not restated
here; they are P-D's and R-D's fixtures.
-/

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

/-- A co-countable part `T` of an interval, retaining an attained supremum, contains a countable
set whose right-limit closure contains the whole interval. One point of `T` is chosen in each
rational open interval meeting it; the attained supremum is added. -/
theorem Set.OrdConnected.exists_countable_subset_rightLimitClosure {I T : Set ℝ}
    (hI : I.OrdConnected) (hT : (I \ T).Countable) (htop : I ∩ {sSup I} ⊆ T) :
    ∃ S ⊆ I ∩ T, S.Countable ∧ I ⊆ rightLimitClosure S := by
  classical
  let G : Set (ℚ × ℚ) := {pq | (Ioo (pq.1 : ℝ) pq.2 ∩ (I ∩ T)).Nonempty}
  let pick : G → ℝ := fun pq => pq.2.some
  let S : Set ℝ := range pick ∪ (I ∩ {sSup I})
  have hpick (pq : G) : pick pq ∈ Ioo (pq.1.1 : ℝ) pq.1.2 ∩ (I ∩ T) := pq.2.some_mem
  refine ⟨S, union_subset (range_subset_iff.mpr fun pq => (hpick pq).2)
    (subset_inter inter_subset_left htop), (countable_range pick).union
      ((countable_singleton _).mono inter_subset_right), fun t ht => ?_⟩
  refine mem_rightLimitClosure_iff.mpr fun ε hε => ?_
  rcases hI.eq_sSup_or_exists_rat_btwn ht hε with h | ⟨q, hqI, htq, hq⟩
  · exact ⟨t, Or.inr ⟨ht, h⟩, le_rfl, by linarith⟩
  · obtain ⟨p₁, htp₁, hp₁q⟩ := exists_rat_btwn htq
    obtain ⟨p₂, hp₁p₂, hp₂q⟩ := exists_rat_btwn hp₁q
    have hsub : Ioo (p₁ : ℝ) p₂ ⊆ I := fun x hx =>
      hI.out ht hqI ⟨(htp₁.trans hx.1).le, (hx.2.trans hp₂q).le⟩
    obtain ⟨x, hx, hxT⟩ := (hT.dense_compl ℝ).inter_open_nonempty (Ioo (p₁ : ℝ) p₂) isOpen_Ioo
      (nonempty_Ioo.mpr hp₁p₂)
    have hxIT : x ∈ I ∩ T := ⟨hsub hx, by_contra fun h => hxT ⟨hsub hx, h⟩⟩
    let pq : G := ⟨(p₁, p₂), x, hx, hxIT⟩
    obtain ⟨⟨h1, h2⟩, -⟩ := hpick pq
    exact ⟨pick pq, Or.inl (mem_range_self pq), (htp₁.trans h1).le,
      by linarith [h2, hp₂q, hq]⟩

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v w
variable {I : Option ℕ → Set ℝ}

/-- **Uniqueness from time-wise convergence on a countable right-dense set.** Let the same actual
H-concentrated sources converge on compact time-intervals, over an interval limit domain, to the
H-concentrated limits `P none` (within `C₁`) and `Q` (within `C₂`), both fully defined over the
limit interval. Let `S` be a countable subset of the interval whose right-limit closure contains
the interval, let BOTH convergences be time-wise at every time of `S`, and let both limits be
future continuous at every other time of the interval. Then ONE actual almost-always isometry of
the two limit pairs, preserving every backward kernel and every distinguished probability, is
defined at EVERY time of the limit interval. -/
theorem ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_of_rightDense
    {P : ∀ o, MetricFlowPair.{u} (I o)} {Q : MetricFlowPair.{u} (I none)} {A₁ A₂ S : Set ℝ}
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A₁}
    {C₂ : MetricFlow.Correspondence.{u, w} (fun o => (withLimit P Q o).flow) A₂} {H : NNReal}
    (hI : (I none).OrdConnected) (hP : ∀ o, (P o).flow.IsHConcentrated H)
    (hQ : Q.flow.IsHConcentrated H)
    (hPt : I none ⊆ (P none).times) (hQt : I none ⊆ Q.times)
    (hSc : S.Countable) (hSI : S ⊆ I none) (hLR : I none ⊆ rightLimitClosure S)
    (hcP : ∀ (t : ℝ) (ht : t ∈ I none), t ∉ S →
      (P none).flow.IsFutureContinuousAt ⟨t, hPt ht⟩)
    (hcQ : ∀ (t : ℝ) (ht : t ∈ I none), t ∉ S → Q.flow.IsFutureContinuousAt ⟨t, hQt ht⟩)
    (h₁ : ∀ t ∈ S, ConvergesWithinOnCompacts P C₁ {t})
    (h₂ : ∀ t ∈ S, ConvergesWithinOnCompacts (withLimit P Q) C₂ {t}) :
    (P none).IsAEIsometricOn Q (I none) := by
  classical
  have hPQ : ∀ o, (withLimit P Q o).flow.IsHConcentrated H
    | some n => hP (some n)
    | none => hQ
  have hnP : volume ((P none).times \ I none) = 0 := by
    rw [Set.sdiff_eq_empty.mpr (P none).subset, measure_empty]
  have hnQ : volume (Q.times \ I none) = 0 := by
    rw [Set.sdiff_eq_empty.mpr Q.subset, measure_empty]
  rcases S.eq_empty_or_nonempty with hSe | ⟨t₀, ht₀⟩
  · -- no right-dense times: the limit domain is empty, and so is the isometry
    have hempty : I none = ∅ := by
      refine subset_empty_iff.mp fun t ht => ?_
      obtain ⟨s, hs, -⟩ := mem_rightLimitClosure_iff.mp (hLR ht) 1 one_pos
      rw [hSe] at hs
      exact hs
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
  -- time-wise convergence at the times of any finite part of `S` retains all of them
  have hF₁ (F : Set ℝ) (hF : F.Finite) (hFS : F ⊆ S) : ConvergesWithinOnCompacts P C₁ F :=
    ConvergesWithinOnCompacts.of_finite hP hF ((h₁ t₀ ht₀).mono (empty_subset _))
      fun t ht => h₁ t (hFS ht)
  have hF₂ (F : Set ℝ) (hF : F.Finite) (hFS : F ⊆ S) :
      ConvergesWithinOnCompacts (withLimit P Q) C₂ F :=
    ConvergesWithinOnCompacts.of_finite hPQ hF ((h₂ t₀ ht₀).mono (empty_subset _))
      fun t ht => h₂ t (hFS ht)
  -- one enumeration of `S` and one sequence of window comparisons retaining its prefixes
  obtain ⟨T, hT⟩ := hSc.exists_eq_range ⟨t₀, ht₀⟩
  obtain ⟨a, b, -, -, hsub, hcof⟩ := hI.exists_Icc_exhaustion
  let K (m : ℕ) : Set ℝ := Icc (a m) (b m)
  let Fm (m : ℕ) : Set ℝ := T '' Iio m
  have hFm (m : ℕ) : (Fm m).Finite := (finite_Iio m).image _
  have hFmS (m : ℕ) : Fm m ⊆ S := by
    rintro _ ⟨j, -, rfl⟩
    rw [hT]
    exact mem_range_self j
  have hzero (m : ℕ) : fDistance ((P none).restrict (hsub m)) (Q.restrict (hsub m))
      (Fm m ∩ K m) = 0 :=
    (hF₁ (Fm m) (hFm m) (hFmS m)).fDistance_restrict_eq_zero (hF₂ (Fm m) (hFm m) (hFmS m))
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
    obtain ⟨j, hj⟩ : t ∈ range T := hT ▸ ht
    filter_upwards [hcof t t (by rw [Icc_self]; exact singleton_subset_iff.mpr (hSI ht)),
      eventually_gt_atTop j] with m hm hjm
    exact (B₀ m).retained ⟨⟨j, hjm, hj⟩, hm (left_mem_Icc.mpr le_rfl)⟩
  obtain ⟨f, hf⟩ := exists_flow_isometry_of_vanishing_window_comparisons (P none) Q K C' B' hrz
    S hSPQ hgood
  -- extend by journal Theorem 4.17 for pairs
  exact exists_aeIsometry_of_flowIsometry_of_rightDense (P none) Q (hP none) hQ hSI hPt hQt hLR
    hnP hnQ hcP hcQ f fun t => congrArg
      (fun m : ProbabilityMeasure (Q.flow.Slice ⟨t, (hSPQ t.2).2⟩) =>
        (m : Measure (Q.flow.Slice ⟨t, (hSPQ t.2).2⟩))) (hf t)

/-- **Uniqueness from time-wise convergence on a co-countable set.** Let the same actual
H-concentrated sources converge on compact time-intervals, over an interval limit domain, to the
H-concentrated limits `P none` (within `C₁`) and `Q` (within `C₂`), both fully defined over the
limit interval. Let `T` contain all but countably many times of the interval and an attained
supremum, let BOTH convergences be time-wise at every time of `T` in the interval, and let both
limits be future continuous at every time of the interval outside `T`. Then ONE actual
almost-always isometry of the two limit pairs, preserving every backward kernel and every
distinguished probability, is defined at EVERY time of the limit interval.

P-F's `ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise` is the case `T = I none` (there
the full definition of both limits follows from the convergence itself). The supremum condition
cannot be dropped: the doubled top slice of P-D and R-D is a counterexample. -/
theorem ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_on
    {P : ∀ o, MetricFlowPair.{u} (I o)} {Q : MetricFlowPair.{u} (I none)} {A₁ A₂ T : Set ℝ}
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A₁}
    {C₂ : MetricFlow.Correspondence.{u, w} (fun o => (withLimit P Q o).flow) A₂} {H : NNReal}
    (hI : (I none).OrdConnected) (hP : ∀ o, (P o).flow.IsHConcentrated H)
    (hQ : Q.flow.IsHConcentrated H)
    (hPt : I none ⊆ (P none).times) (hQt : I none ⊆ Q.times)
    (hT : (I none \ T).Countable) (htop : I none ∩ {sSup (I none)} ⊆ T)
    (hcP : ∀ (t : ℝ) (ht : t ∈ I none), t ∉ T →
      (P none).flow.IsFutureContinuousAt ⟨t, hPt ht⟩)
    (hcQ : ∀ (t : ℝ) (ht : t ∈ I none), t ∉ T → Q.flow.IsFutureContinuousAt ⟨t, hQt ht⟩)
    (h₁ : ∀ t ∈ I none ∩ T, ConvergesWithinOnCompacts P C₁ {t})
    (h₂ : ∀ t ∈ I none ∩ T, ConvergesWithinOnCompacts (withLimit P Q) C₂ {t}) :
    (P none).IsAEIsometricOn Q (I none) := by
  classical
  obtain ⟨S₀, hS₀, hS₀c, hS₀R⟩ := hI.exists_countable_subset_rightLimitClosure hT htop
  -- the discontinuity times of both limits inside `T` (countable by journal Corollary 4.11)
  let D₁ : Set ℝ := Subtype.val '' {t : (P none).times | ¬ (P none).flow.IsTimeContinuousAt t}
  let D₂ : Set ℝ := Subtype.val '' {t : Q.times | ¬ Q.flow.IsTimeContinuousAt t}
  let S : Set ℝ := S₀ ∪ (I none ∩ T ∩ D₁) ∪ (I none ∩ T ∩ D₂)
  have hSc : S.Countable :=
    (hS₀c.union ((((P none).countable_not_isTimeContinuousAt (hP none)).image _).mono
      inter_subset_right)).union
      (((Q.countable_not_isTimeContinuousAt hQ).image _).mono inter_subset_right)
  have hST : S ⊆ I none ∩ T := by
    rintro t ((h | h) | h)
    exacts [hS₀ h, h.1, h.1]
  have hLR : I none ⊆ rightLimitClosure S := fun t ht => by
    refine mem_rightLimitClosure_iff.mpr fun ε hε => ?_
    obtain ⟨s, hs, hts, hsε⟩ := mem_rightLimitClosure_iff.mp (hS₀R ht) ε hε
    exact ⟨s, Or.inl (Or.inl hs), hts, hsε⟩
  refine ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_of_rightDense hI hP hQ hPt hQt hSc
    (hST.trans inter_subset_left) hLR (fun t ht htS => ?_) (fun t ht htS => ?_)
    (fun t ht => h₁ t (hST ht)) (fun t ht => h₂ t (hST ht))
  · by_cases htT : t ∈ T
    · refine IsTimeContinuousAt.future _ _ ?_
      by_contra hc
      exact htS (Or.inl (Or.inr ⟨⟨ht, htT⟩, ⟨t, hPt ht⟩, hc, rfl⟩))
    · exact hcP t ht htT
  · by_cases htT : t ∈ T
    · refine IsTimeContinuousAt.future _ _ ?_
      by_contra hc
      exact htS (Or.inr ⟨⟨ht, htT⟩, ⟨t, hQt ht⟩, hc, rfl⟩)
    · exact hcQ t ht htT

end Bamler.MetricFlowPair

namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u w

/-- **Corrected journal Theorem 7.6 on a fixed interval, with uniqueness.** Under the hypotheses
of `exists_futureContinuous_limit_of_full_bounds`, the same subsequence, mean limit `D`,
future-continuous limit `R` (fully defined, in `F^J_I(H, V, b, r)` for every `J ⊆ I`) and ONE
complete separable correspondence exist, with normal convergence, time-wise convergence at every
continuity time of `D` and at an attained supremum, and uniformity over compact sets of such
times on which `D` is continuous. Moreover `R` is unique up to actual isometry over the WHOLE
interval: every H-concentrated future-continuous pair `R'` fully defined on `I`, to which the
same subsequence converges on compact time-intervals, within ANY correspondence, time-wise at
every continuity time of `D` and at an attained supremum, is isometric to `R` by ONE actual
almost-always isometry of pairs defined at EVERY time of `I`.

This is R-D's corrected contract (the project notes). The printed uniqueness
clause, which asks nothing at a discontinuous `t_max`, is false (doubled top slice); retaining
`t_max ∈ I` in the time-wise clause restores uniqueness over all of `I`. -/
theorem exists_futureContinuous_limit_of_full_bounds_unique
    {I : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : OrdConnected I) (hbounded : BddAbove I) (hvol : volume I ≠ ∞) (hr : 0 < r)
    (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ℕ → MetricFlowPair.{u} I) (hP : ∀ n, (P n).CompactnessBounds I H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : I → ℝ,
      (∀ t : I, Tendsto (fun n => (P (φ n)).conjugate.meanDistance
        ⟨t, (hP (φ n)).fully t.2⟩) atTop (𝓝 (D t))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ R : MetricFlowPair.{u} I, R.times = I ∧ R.flow.IsFutureContinuous ∧
        (∀ J ⊆ I, R.CompactnessBounds J H V b r) ∧
        (∀ t : R.times, (ContinuousAt D ⟨t, R.subset t.2⟩ ∨ (t : ℝ) = sSup I) →
          R.conjugate.meanDistance t = D ⟨t, R.subset t.2⟩) ∧
        (∀ t : R.times, (∃ s ∈ I, s < (t : ℝ)) →
          (R.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, R.subset t.2⟩)) ∧
        (∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (sequenceFamily (P ∘ φ) R o).flow) I,
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
          (∀ n, C.times (some n) = (P (φ n)).times) ∧
          (∀ t : I, (ContinuousAt D t ∨ (t : ℝ) = sSup I) → (t : ℝ) ∈ C.times none) ∧
          ConvergesWithin (sequenceFamily (P ∘ φ) R) C ∅ ∧
          (∀ t : I, (ContinuousAt D t ∨ (t : ℝ) = sSup I) →
            ConvergesWithin (sequenceFamily (P ∘ φ) R) C {(t : ℝ)}) ∧
          (∀ t : R.times, R.flow.IsTimeContinuousAt t →
            ((∃ s ∈ I, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, R.subset t.2⟩) →
            ConvergesWithin (sequenceFamily (P ∘ φ) R) C {(t : ℝ)}) ∧
          ∀ J : Set ℝ, IsCompact J → J ⊆ I →
            (∀ t : I, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup I) →
            ContinuousOn D {t | (t : ℝ) ∈ J} →
            ConvergesWithin (sequenceFamily (P ∘ φ) R) C J) ∧
        ∀ (R' : MetricFlowPair.{u} I) (A' : Set ℝ)
          (C' : MetricFlow.Correspondence.{u, w}
            (fun o => (sequenceFamily (P ∘ φ) R' o).flow) A'),
          R'.times = I → R'.flow.IsHConcentrated H → R'.flow.IsFutureContinuous →
          (∀ t : I, (ContinuousAt D t ∨ (t : ℝ) = sSup I) →
            ConvergesWithinOnCompacts (sequenceFamily (P ∘ φ) R') C' {(t : ℝ)}) →
          R.IsAEIsometricOn R' I := by
  obtain ⟨φ, hφ, D, hlim, hDc, R, hR, hRfc, hRb, hRm, hRc, C, hCc, hCs, hCt, hCn, hC₀, htw, htwR,
      hconv⟩ := exists_futureContinuous_limit_of_full_bounds hI hbounded hvol hr hb P hP
  refine ⟨φ, hφ, D, hlim, hDc, R, hR, hRfc, hRb, hRm, hRc,
    ⟨C, hCc, hCs, hCt, hCn, hC₀, htw, htwR, hconv⟩, fun R' A' C' hR' hR'H hR'fc h' => ?_⟩
  -- the retained times: continuity times of `D` and the attained supremum
  let T : Set ℝ := {t | ∃ h : t ∈ I, ContinuousAt D ⟨t, h⟩ ∨ t = sSup I}
  have hT : (I \ T).Countable := by
    refine (hDc.image Subtype.val).mono fun t ht => ?_
    obtain ⟨htI, htT⟩ := ht
    refine ⟨⟨t, htI⟩, fun hc => htT ?_, rfl⟩
    exact ⟨htI, Or.inl hc⟩
  have htop : I ∩ {sSup I} ⊆ T := fun t ht => ⟨ht.1, Or.inr ht.2⟩
  have hincl : ∀ a c : ℝ, Icc a c ⊆ I → ∀ᶠ _n : ℕ in atTop, Icc a c ⊆ I :=
    fun _ _ h => Eventually.of_forall fun _ => h
  have hfam : ∀ o, (sequenceFamily (P ∘ φ) R o).flow.IsHConcentrated H
    | some n => (hP (φ n)).concentrated
    | none => (hRb ∅ (empty_subset _)).concentrated
  revert C' h'
  rw [← withLimit_sequenceFamily (P ∘ φ) R R']
  intro C' h'
  exact ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_on (I := fun _ => I)
    (P := sequenceFamily (P ∘ φ) R) (T := T) hI hfam hR'H hR.symm.subset hR'.symm.subset hT htop
    (fun _ _ _ => hRfc _) (fun _ _ _ => hR'fc _)
    (fun t ht => (htw ⟨t, ht.1⟩ (by
      obtain ⟨_, hg⟩ := ht.2
      exact hg)).convergesWithinOnCompacts hincl)
    (fun t ht => h' ⟨t, ht.1⟩ (by
      obtain ⟨_, hg⟩ := ht.2
      exact hg))

end Bamler.MetricFlowPair
