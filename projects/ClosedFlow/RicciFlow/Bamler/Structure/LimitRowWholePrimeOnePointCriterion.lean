/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-! # Per-index criteria for convergence within a correspondence

Journal Definitions 6.7 and 6.10 (Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`).

With the empty uniformity set, convergence of conjugate heat flows within a correspondence
(`ConjugateFlowConvergesWithin`) holds exactly when, for every tolerance `δ > 0`, eventually some
single exceptional set of volume `≤ δ` satisfies the time-set conditions at that index and gives
the `W₁` bound `δ` off it (`conjugateFlowConvergesWithin_empty_iff`). The forward direction reads
the conditions off the given sequence; the converse picks the exceptional sets along a diagonal
`m(n) → ∞` (`onePoint_exists_diagonal`).

On compact intervals it suffices to test the rational intervals (`onePoint_exists_rat_Icc`): the
part of a real interval outside an inner rational interval is added to the exceptional set
(`onePointGood_restrictTime_mono`). For points this gives
`pointConvergesWithin_empty_iff_good`.
-/

set_option autoImplicit false
noncomputable section
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure Filter
open scoped ENNReal Topology
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
universe u v
namespace RicciFlow.Bamler.Structure

/-- **A diagonal sequence of levels.** If for every level `m` the property `G n m` holds for all
large `n`, then some levels `m(n) → ∞` have `G n (m n)` for all large `n`: take for `m(n)` the
largest `m ≤ n` such that `G n m'` holds for every `m' ≤ m`. -/
theorem onePoint_exists_diagonal (G : ℕ → ℕ → Prop) (h : ∀ m, ∀ᶠ n in atTop, G n m) :
    ∃ mm : ℕ → ℕ, Tendsto mm atTop atTop ∧ ∀ᶠ n in atTop, G n (mm n) := by
  classical
  let P : ℕ → ℕ → Prop := fun n m => ∀ m' ≤ m, G n m'
  have hP : ∀ M, ∀ᶠ n in atTop, P n M := by
    intro M
    induction M with
    | zero =>
      filter_upwards [h 0] with n hn m' hm'
      rw [Nat.le_zero.1 hm']
      exact hn
    | succ M ih =>
      filter_upwards [ih, h (M + 1)] with n hn hn' m' hm'
      rcases Nat.le_succ_iff.1 hm' with hm' | rfl
      · exact hn m' hm'
      · exact hn'
  refine ⟨fun n => Nat.findGreatest (P n) n, tendsto_atTop.2 fun M => ?_, ?_⟩
  · filter_upwards [hP M, eventually_ge_atTop M] with n hn hMn
    exact Nat.le_findGreatest hMn hn
  · filter_upwards [hP 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn _ le_rfl

/-- `((m : ℝ≥0∞) + 1)⁻¹` is positive. -/
theorem onePoint_inv_succ_pos (m : ℕ) : 0 < ((m : ℝ≥0∞) + 1)⁻¹ :=
  ENNReal.inv_pos.2 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top m, ENNReal.one_ne_top⟩)

/-- **A rational inner interval.** Every real `[a, b]` contains a rational `[a', b']` whose
complement in `[a, b]` has volume at most any given `ε > 0`. -/
theorem onePoint_exists_rat_Icc (a b : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a' b' : ℚ, Icc (a' : ℝ) b' ⊆ Icc a b ∧ volume (Icc a b \ Icc (a' : ℝ) b') ≤ ε := by
  rcases le_or_gt b a with hba | hab
  · refine ⟨1, 0, fun t ht => absurd (ht.1.trans ht.2) (by norm_num), ?_⟩
    calc volume (Icc a b \ Icc ((1 : ℚ) : ℝ) ((0 : ℚ) : ℝ)) ≤ volume (Icc a b) :=
          measure_mono sdiff_subset
      _ = 0 := by rw [Real.volume_Icc, ENNReal.ofReal_eq_zero]; linarith
      _ ≤ ε := bot_le
  · obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hr : 0 < r := ENNReal.ofReal_pos.1 hr0
    set η : ℝ := min ((b - a) / 3) (r / 2) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hηr : η ≤ r / 2 := min_le_right _ _
    obtain ⟨a', ha'1, ha'2⟩ := exists_rat_btwn (show a < a + η by linarith)
    obtain ⟨b', hb'1, hb'2⟩ := exists_rat_btwn (show b - η < b by linarith)
    refine ⟨a', b', Icc_subset_Icc ha'1.le hb'2.le, ?_⟩
    have hsub : Icc a b \ Icc (a' : ℝ) b' ⊆ Ico a (a' : ℝ) ∪ Ioc (b' : ℝ) b := by
      rintro t ⟨⟨h1, h2⟩, h3⟩
      by_cases ht : t < a'
      · exact Or.inl ⟨h1, ht⟩
      · refine Or.inr ⟨?_, h2⟩
        by_contra ht'
        exact h3 ⟨not_lt.1 ht, not_lt.1 ht'⟩
    calc volume (Icc a b \ Icc (a' : ℝ) b')
        ≤ volume (Ico a (a' : ℝ) ∪ Ioc (b' : ℝ) b) := measure_mono hsub
      _ ≤ volume (Ico a (a' : ℝ)) + volume (Ioc (b' : ℝ) b) := measure_union_le _ _
      _ = ENNReal.ofReal ((a' : ℝ) - a) + ENNReal.ofReal (b - b') := by
          rw [Real.volume_Ico, Real.volume_Ioc]
      _ = ENNReal.ofReal (((a' : ℝ) - a) + (b - b')) :=
          (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ε := hrε.le

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **The conditions of Definition 6.7 at one index**, with the empty uniformity set: an
exceptional set `D` of volume `≤ δ` inside the ambient times, the agreement of the truncations
off `D` and their embedding there, and the `W₁` bound `δ` off `D` at index `n`. -/
def OnePointGood (C : Correspondence.{u, v} F A) (S : Option ℕ → Set ℝ)
    (hS : ∀ o, S o ⊆ I o) (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) (n : ℕ)
    (δ : ℝ≥0∞) (D : Set ℝ) : Prop :=
  (NullMeasurableSet D volume ∧ D ⊆ A) ∧ volume D ≤ δ ∧
    ((S (some n) ∩ A) \ D = (S none ∩ A) \ D ∧
      (S none ∩ A) \ D ⊆ C.commonTimes (some n) none) ∧
    ∀ (t : ℝ) (hn : t ∈ S (some n)) (h₀ : t ∈ S none)
      (hc : t ∈ C.commonTimes (some n) none), t ∉ D →
        wassersteinOnePrimal
          (((μ (some n)).probability ⟨t, hn⟩).map (C.embedding (some n) ⟨t, hc.1⟩))
          (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤ δ

/-- The one-index conditions are monotone in the tolerance. -/
theorem OnePointGood.mono {C : Correspondence.{u, v} F A} {S : Option ℕ → Set ℝ}
    {hS : ∀ o, S o ⊆ I o} {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {n : ℕ}
    {δ δ' : ℝ≥0∞} {D : Set ℝ} (h : OnePointGood C S hS μ n δ D) (hδ : δ ≤ δ') :
    OnePointGood C S hS μ n δ' D :=
  ⟨h.1, h.2.1.trans hδ, h.2.2.1, fun t hn h₀ hc htD => (h.2.2.2 t hn h₀ hc htD).trans hδ⟩

/-- **Convergence within, by one-index conditions.** With the empty uniformity set,
conjugate flows converge within the correspondence exactly when for every `δ > 0`, eventually
some exceptional set satisfies the one-index conditions with tolerance `δ`. -/
theorem conjugateFlowConvergesWithin_empty_iff (C : Correspondence.{u, v} F A)
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) :
    C.ConjugateFlowConvergesWithin S hS μ ∅ ↔
      ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop, ∃ D, OnePointGood C S hS μ n δ D := by
  constructor
  · rintro ⟨-, -, D, hD, hset, hvol, hW⟩ δ hδ
    filter_upwards [hset, ENNReal.tendsto_nhds_zero.1 hvol δ hδ, hW δ hδ] with n hn hv hw
    exact ⟨D n, hD n, hv, ⟨hn.2.1, hn.2.2⟩, hw⟩
  · intro h
    obtain ⟨mm, hmm, hG⟩ := onePoint_exists_diagonal
      (fun n m => ∃ D, OnePointGood C S hS μ n ((m : ℝ≥0∞) + 1)⁻¹ D)
      fun m => h _ (onePoint_inv_succ_pos m)
    have hsel : ∀ n, ∃ D : Set ℝ, (NullMeasurableSet D volume ∧ D ⊆ A) ∧
        ((∃ D', OnePointGood C S hS μ n ((mm n : ℝ≥0∞) + 1)⁻¹ D') →
          OnePointGood C S hS μ n ((mm n : ℝ≥0∞) + 1)⁻¹ D) := by
      intro n
      by_cases hn : ∃ D', OnePointGood C S hS μ n ((mm n : ℝ≥0∞) + 1)⁻¹ D'
      · obtain ⟨D', hD'⟩ := hn
        exact ⟨D', hD'.1, fun _ => hD'⟩
      · exact ⟨∅, ⟨nullMeasurableSet_empty, empty_subset _⟩, fun h' => absurd h' hn⟩
    choose D hDA hDg using hsel
    have hDgood : ∀ᶠ n in atTop, OnePointGood C S hS μ n ((mm n : ℝ≥0∞) + 1)⁻¹ (D n) := by
      filter_upwards [hG] with n hn
      exact hDg n hn
    have hsmall : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ((mm n : ℝ≥0∞) + 1)⁻¹ ≤ ε := by
      intro ε hε
      obtain ⟨M, hM⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      filter_upwards [tendsto_atTop.1 hmm M] with n hn
      refine le_trans ?_ hM.le
      exact ENNReal.inv_le_inv.2 (le_add_right (by exact_mod_cast hn))
    refine ⟨empty_subset _, Eventually.of_forall fun _ => empty_subset _, D, fun n => ?_, ?_, ?_,
      ?_⟩
    · exact hDA n
    · filter_upwards [hDgood] with n hn
      exact ⟨fun _ ht => ht.1.elim, hn.2.2.1.1, hn.2.2.1.2⟩
    · refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      filter_upwards [hDgood, hsmall ε hε] with n hn hs
      exact hn.2.1.trans hs
    · intro ε hε
      filter_upwards [hDgood, hsmall ε hε] with n hn hs
      intro t ht h₀ hc htD
      exact (hn.2.2.2 t ht h₀ hc htD).trans hs

/-- **Enlarging the interval.** One-index conditions on an inner interval `[a', b']` give the
conditions on `[a, b]`, adding the rest of `[a, b]` to the exceptional set and its volume to
the tolerance. -/
theorem onePointGood_restrictTime_mono (C : Correspondence.{u, v} F A)
    (hA : NullMeasurableSet A volume) (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) {a b a' b' : ℝ}
    (hsub : Icc a' b' ⊆ Icc a b) {n : ℕ} {δ : ℝ≥0∞} {D : Set ℝ}
    (h : OnePointGood (C.restrictTime (inter_subset_left : A ∩ Icc a' b' ⊆ A)) S hS μ n δ D) :
    OnePointGood (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)) S hS μ n
      (δ + volume (Icc a b \ Icc a' b')) (D ∪ (A ∩ Icc a b) \ Icc a' b') := by
  obtain ⟨⟨hDm, hDA⟩, hDv, ⟨hDeq, hDc⟩, hDW⟩ := h
  have key : ∀ X : Set ℝ, (X ∩ (A ∩ Icc a b)) \ (D ∪ (A ∩ Icc a b) \ Icc a' b') =
      (X ∩ (A ∩ Icc a' b')) \ D := by
    intro X
    ext t
    constructor
    · rintro ⟨⟨hX, hA', hab⟩, hnot⟩
      have h2 : t ∈ Icc a' b' := by
        by_contra h
        exact hnot (Or.inr ⟨⟨hA', hab⟩, h⟩)
      exact ⟨⟨hX, hA', h2⟩, fun h => hnot (Or.inl h)⟩
    · rintro ⟨⟨hX, hA', h2⟩, h1⟩
      refine ⟨⟨hX, hA', hsub h2⟩, ?_⟩
      rintro (h | ⟨_, h⟩)
      · exact h1 h
      · exact h h2
  refine ⟨⟨hDm.union ((hA.inter measurableSet_Icc.nullMeasurableSet).diff
      measurableSet_Icc.nullMeasurableSet),
    union_subset (hDA.trans (inter_subset_inter_right _ hsub)) sdiff_subset⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact (measure_union_le _ _).trans
      (add_le_add hDv (measure_mono (sdiff_subset_sdiff_left inter_subset_right)))
  · rw [key, key]
    exact hDeq
  · rw [key]
    intro t ht
    have h := hDc ht
    exact ⟨⟨h.1.1, h.1.2.1, hsub h.1.2.2⟩, ⟨h.2.1, h.2.2.1, hsub h.2.2.2⟩⟩
  · intro t hn h₀ hc htD
    have ht' : t ∈ Icc a' b' := by
      by_contra h
      exact htD (Or.inr ⟨hc.1.2, h⟩)
    have hc' : t ∈ (C.restrictTime (inter_subset_left : A ∩ Icc a' b' ⊆ A)).commonTimes
        (some n) none := ⟨⟨hc.1.1, hc.1.2.1, ht'⟩, ⟨hc.2.1, hc.2.2.1, ht'⟩⟩
    exact (hDW t hn h₀ hc' fun h => htD (Or.inl h)).trans le_self_add

/-- **Convergence on compacts, by rational intervals and one-index conditions.** With the empty
uniformity set and a null-measurable ambient time set, conjugate flows converge within the
correspondence on compact intervals exactly when, on every rational interval of the limit
truncation and at every level `m`, eventually some exceptional set satisfies the one-index
conditions with tolerance `1/(m+1)`. -/
theorem conjugateFlowConvergesWithinOnCompacts_empty_iff (C : Correspondence.{u, v} F A)
    (hA : NullMeasurableSet A volume) (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) :
    C.ConjugateFlowConvergesWithinOnCompacts S hS μ ∅ ↔
      ∀ a b : ℚ, Icc (a : ℝ) b ⊆ S none → ∀ m : ℕ, ∀ᶠ n in atTop, ∃ D,
        OnePointGood (C.restrictTime (inter_subset_left : A ∩ Icc (a : ℝ) b ⊆ A)) S hS μ n
          ((m : ℝ≥0∞) + 1)⁻¹ D := by
  unfold Correspondence.ConjugateFlowConvergesWithinOnCompacts
  constructor
  · intro h a b hab m
    have h1 := h a b hab
    rw [empty_inter, conjugateFlowConvergesWithin_empty_iff] at h1
    exact h1 _ (onePoint_inv_succ_pos m)
  · intro h a b hab
    rw [empty_inter, conjugateFlowConvergesWithin_empty_iff]
    intro δ hδ
    obtain ⟨a', b', hsub, hvol⟩ := onePoint_exists_rat_Icc a b (ENNReal.half_pos hδ.ne')
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (ENNReal.half_pos hδ.ne').ne'
    filter_upwards [h a' b' (hsub.trans hab) m] with n hn
    obtain ⟨D, hD⟩ := hn
    refine ⟨_, (onePointGood_restrictTime_mono C hA S hS μ hsub hD).mono ?_⟩
    calc ((m : ℝ≥0∞) + 1)⁻¹ + volume (Icc a b \ Icc (a' : ℝ) b') ≤ δ / 2 + δ / 2 :=
          add_le_add ((ENNReal.inv_le_inv.2 le_self_add).trans hm.le) hvol
      _ = δ := ENNReal.add_halves δ

/-- **The one-index conditions for points**: those of the backward kernel flows of the points on
their open pasts (the kernel form of Definition 6.10). -/
def PointGood (C : Correspondence.{u, v} F A) (T : ∀ o, I o) (x : ∀ o, (F o).Slice (T o))
    (n : ℕ) (δ : ℝ≥0∞) (D : Set ℝ) : Prop :=
  OnePointGood C (fun o => I o ∩ Iio (T o : ℝ)) (fun _ => inter_subset_left)
    (fun o => kernelFlowFrom (F o) (T o) (x o) inter_subset_left fun _ hs => hs.2.le) n δ D

/-- **Point convergence within, by rational intervals and one-index conditions.** With a
null-measurable ambient time set, points converge within the correspondence exactly when their
times converge and, on every rational interval of the open past of the limit point and at every
level `m`, eventually some exceptional set satisfies the one-index conditions with tolerance
`1/(m+1)`. -/
theorem pointConvergesWithin_empty_iff_good (C : Correspondence.{u, v} F A)
    (hA : NullMeasurableSet A volume) (T : ∀ o, I o) (x : ∀ o, (F o).Slice (T o)) :
    C.PointConvergesWithin T x ∅ ↔
      Tendsto (fun n => ((T (some n) : ℝ))) atTop (𝓝 (T none)) ∧
        ∀ a b : ℚ, Icc (a : ℝ) b ⊆ I none ∩ Iio (T none : ℝ) → ∀ m : ℕ, ∀ᶠ n in atTop, ∃ D,
          PointGood (C.restrictTime (inter_subset_left : A ∩ Icc (a : ℝ) b ⊆ A)) T x n
            ((m : ℝ≥0∞) + 1)⁻¹ D :=
  (pointConvergesWithin_iff C T x ∅).trans
    (and_congr Iff.rfl (conjugateFlowConvergesWithinOnCompacts_empty_iff C hA _ _ _))

end RicciFlow.Bamler.Structure
