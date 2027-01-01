/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairFutureContinuousVarying
import RicciFlow.Bamler.MetricFlow.PairVaryingTimewiseLimit
/-!
# The future-continuous limit over varying intervals (corrected journal Theorem 7.6, general)

Journal Theorem 7.6 (Inventiones 2023, p. 1225; arXiv label `Thm_compactness_CF_conv_fut_cont`,
lines 4229-4250 of the pinned TeX) is stated for intervals `I^i → I^∞` with
`sup I^i ≤ t_max = sup I^∞ < ∞`. As printed, its uniqueness clause fails at a discontinuous
`t_max ∈ I^∞` and its time-wise clause fails at a least time where the limiting mean jumps; both
errors were proved by P-D and re-derived by R-D
(the project notes,
section B and "Minimal corrected 7.6 contract"). R-H showed that the uniformity clause needs the
limiting mean to be continuous on the compact test set (the project notes,
consumer 2).

This module proves the corrected statement in the GENERAL varying-interval case, with exactly the
hypotheses of the varying-interval Theorem 7.7 (`exists_timewise_limit_of_varying_intervals`,
W-6): an interval `Iinf` bounded above, whose past may be UNBOUNDED and whose top need not be
attained (`sSup (I n) < sSup Iinf` is allowed); intervals `I n ⊆ Iic (sSup Iinf)` converging to
`Iinf` by pointwise eventual membership; original pairs fully defined over `I n` in
`F^{Iinf ∩ {sSup Iinf}}_{I n}(H, V, b, r)`. There is no lower-bound and no common-top hypothesis.

* `exists_futureContinuous_limit_of_varying_intervals`: after one subsequence there is a
  future-continuous limit `R`, fully defined over `Iinf`, in `F^J_{Iinf}(H, V, b, r)` for every
  `J ⊆ Iinf` (including the printed `J = ∅`), with mean the pointwise limit `D` of the original
  means at every continuity time of `D` and at an attained supremum, and ONE complete separable
  correspondence of the original flows and `R`. In it the convergence holds on compact
  time-intervals: normally, time-wise at every continuity time of `D` and at an attained
  supremum, and uniformly over every compact set of such times on which `D` is continuous. If
  `Iinf` is bounded below, the same holds in the whole-domain sense of Definition 6.1.
* `exists_futureContinuous_limit_of_varying_intervals_unique`: in addition, `R` is unique up to
  actual isometry over ALL of `Iinf` among H-concentrated future-continuous pairs fully defined
  over `Iinf` to which the same subsequence converges on compact time-intervals, within any
  correspondence, time-wise at those times.

Difference from the printed statement: the time-wise and uniformity clauses are indexed by the
continuity times of the limiting MEAN `D` together with an attained supremum, not by the
continuity times of `X^∞` (they differ at a least time where `D` jumps, excluded here, and at
`t_max`, added here); compact test sets carry the continuity of `D` on them.

Route: P-H's bounded common-top proof
(`exists_futureContinuous_limit_of_varying_intervals_of_bddBelow_of_common_top`,
`PairFutureContinuousVarying`), with P-G's bounded Theorem 7.7 replaced by W-5
(`exists_varying_timewise_limit_on_compacts`, with `S = ∅`), which provides the original-mean
limit `D`, its countable discontinuity set and an actual limit `Q` with mean `D` at every time.
P-D's representative completes `Q` at the continuity times of `D` and the attained supremum; the
compact-interval convergence is transported along the almost-always isometry by P-G4's
`ConvergesWithinOnCompacts.transportLimit`; for a bounded limit interval the whole-domain form
follows from P-G5's `ConvergesWithinOnCompacts.convergesWithin_of_bounded`. Uniqueness is P-H's
co-countable-set form `ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_on` through
`withLimit_varyingFamily`, exactly as in the bounded case.
-/

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u w

/-- **Corrected journal Theorem 7.6 over varying intervals, existence.** Let the intervals
`I n ⊆ Iic T`, `T = sSup Iinf`, converge to the interval `Iinf` (bounded above; the past may be
UNBOUNDED and the top need not be attained) by pointwise eventual membership, and let the
ORIGINAL pairs `P n` be fully defined over `I n`, in `F^{Iinf ∩ {T}}_{I n}(H, V, b, r)`. After
passing to ONE subsequence, with `D` the pointwise limit of the original means (countably many
discontinuities), there is an actual limit pair `R` over `Iinf`:

* fully defined, future continuous at EVERY time, in `F^J_{Iinf}(H, V, b, r)` for EVERY
  `J ⊆ Iinf` (including the printed `J = ∅`);
* with mean `D` at every continuity time of `D` and at an attained supremum, and time
  continuous, at every time having an earlier time, exactly where `D` is continuous;

and ONE complete separable correspondence of the ORIGINAL flows and `R`, embedding every retained
time, in which the convergence on compact time-intervals is normal, time-wise at every
continuity time of `D` and at an attained supremum (hence at every time where `R` is time
continuous, unless it is a least time where `D` jumps), and uniform over every compact
`J ⊆ Iinf` of such times on which `D` is continuous. If `Iinf` is bounded below, each of these
convergence clauses also holds in the whole-domain sense of Definition 6.1.

This is R-D's corrected contract (the project notes) with R-H's continuity
condition on compact test sets, without the lower-bound and common-top hypotheses of
`exists_futureContinuous_limit_of_varying_intervals_of_bddBelow_of_common_top`. -/
theorem exists_futureContinuous_limit_of_varying_intervals
    {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t, t ∈ Iinf ↔ ∀ᶠ n in atTop, t ∈ I n)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Iinf → ℝ,
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ R : MetricFlowPair.{u} Iinf, R.times = Iinf ∧ R.flow.IsFutureContinuous ∧
        (∀ J ⊆ Iinf, R.CompactnessBounds J H V b r) ∧
        (∀ t : R.times, (ContinuousAt D ⟨t, R.subset t.2⟩ ∨ (t : ℝ) = sSup Iinf) →
          R.conjugate.meanDistance t = D ⟨t, R.subset t.2⟩) ∧
        (∀ t : R.times, (∃ s ∈ Iinf, s < (t : ℝ)) →
          (R.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, R.subset t.2⟩)) ∧
        ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R o).flow) Iinf,
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
          (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) → (t : ℝ) ∈ C.times none) ∧
          ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C ∅ ∧
          (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
            ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C
              {(t : ℝ)}) ∧
          (∀ t : R.times, R.flow.IsTimeContinuousAt t →
            ((∃ s ∈ Iinf, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, R.subset t.2⟩) →
            ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C
              {(t : ℝ)}) ∧
          (∀ J : Set ℝ, IsCompact J → J ⊆ Iinf →
            (∀ t : Iinf, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
            ContinuousOn D {t | (t : ℝ) ∈ J} →
            ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C J) ∧
          (BddBelow Iinf →
            ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C ∅ ∧
            (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
              ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C {(t : ℝ)}) ∧
            (∀ t : R.times, R.flow.IsTimeContinuousAt t →
              ((∃ s ∈ Iinf, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, R.subset t.2⟩) →
              ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C {(t : ℝ)}) ∧
            ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf →
              (∀ t : Iinf, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
              ContinuousOn D {t | (t : ℝ) ∈ J} →
              ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C J) := by
  obtain ⟨φ, hφ, D, hlim, -, -, hDc, -, -, -, -, -, -, -, -, -, -, -, -, Q, hQ, hQb, -, hQv,
      hQm, -, C, hCc, hCs, hCn, hconv⟩ :=
    exists_varying_timewise_limit_on_compacts hI hIinf hbdd hsup hmem countable_empty
      (empty_subset _) hr hb P hfull hP
  have hfin (t : Q.times) : Q.conjugate.variance t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQv t)
  obtain ⟨R, hR, hRH, -, hRfc, hRm, hRc, -, e, he⟩ :=
    exists_futureContinuous_representative_of_continuity_times Q hQb.concentrated hIinf hbdd hQ
      hfin D hQm
  have hgood (t : Iinf) (ht : ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) : (t : ℝ) ∈ e.times :=
    he (ht.elim (fun h => Or.inl ⟨t.2, h⟩) fun h => Or.inr ⟨t.2, h⟩)
  -- the controlled bounds of the representative
  have hR₀ : R.CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r :=
    (hQb.mono hIinf hbdd inter_subset_left).of_concentrated_aeIsometry hIinf hbdd e
      (fun t ht => he (Or.inr ht)) hRH
  have hRb (J : Set ℝ) (hJI : J ⊆ Iinf) : R.CompactnessBounds J H V b r :=
    { fully := hJI.trans hR.symm.subset
      concentrated := hRH
      terminal := fun hT => hR₀.terminal ⟨hJI hT, rfl⟩
      left_limit := fun _ => R.conjugate.leftVarianceLimsup_le_of_variance_bound (H := H)
        fun t ht => hR₀.variance_le_of_lt hIinf hbdd t ht }
  have hRm' (t : R.times) (ht : ContinuousAt D ⟨t, R.subset t.2⟩ ∨ (t : ℝ) = sSup Iinf) :
      R.conjugate.meanDistance t = D ⟨t, R.subset t.2⟩ :=
    hRm t (ht.imp_left fun h => ⟨R.subset t.2, h⟩)
  refine ⟨φ, hφ, D, hlim, hDc, R, hR, hRfc, hRb, hRm', hRc, ?_⟩
  -- transport the correspondence of `Q` to `R` along `e`
  rw [← withLimit_varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q R]
  have hsing (t : Iinf) : ContinuousOn D {s : Iinf | (s : ℝ) ∈ ({(t : ℝ)} : Set ℝ)} :=
    continuousOn_setOf_coe_mem_of_subsingleton D subsingleton_singleton
  have htw (t : Iinf) (ht : ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) :
      ConvergesWithinOnCompacts (withLimit (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) R)
        (transportLimit C e) {(t : ℝ)} :=
    (hconv {(t : ℝ)} isCompact_singleton (singleton_subset_iff.mpr t.2) (hsing t)).transportLimit
      e (singleton_subset_iff.mpr (hgood t ht))
  have hJ (J : Set ℝ) (hJ : IsCompact J) (hJI : J ⊆ Iinf)
      (hgJ : ∀ t : Iinf, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup Iinf)
      (hDJ : ContinuousOn D {t | (t : ℝ) ∈ J}) :
      ConvergesWithinOnCompacts (withLimit (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) R)
        (transportLimit C e) J :=
    (hconv J hJ hJI hDJ).transportLimit e fun t ht => hgood ⟨t, hJI ht⟩ (hgJ _ ht)
  have h₀ : ConvergesWithinOnCompacts
      (withLimit (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) R) (transportLimit C e) ∅ :=
    hJ ∅ isCompact_empty (empty_subset _) (fun _ h => absurd h (notMem_empty _))
      (continuousOn_setOf_coe_mem_of_subsingleton D subsingleton_empty)
  -- the source-literal clause: time continuity of `R` at a time having an earlier time
  have hlit (t : R.times) (htc : R.flow.IsTimeContinuousAt t)
      (hor : (∃ s ∈ Iinf, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, R.subset t.2⟩) :
      ContinuousAt D ⟨t, R.subset t.2⟩ ∨ ((⟨t, R.subset t.2⟩ : Iinf) : ℝ) = sSup Iinf := by
    refine Or.inl ?_
    rcases hor with h | h
    · exact (hRc t h).mp htc
    · exact h
  refine ⟨transportLimit C e, hCc, hCs, fun t ht => ⟨by rw [hCn]; exact t.2, hgood t ht⟩, h₀,
    htw, fun t htc hor => htw _ (hlit t htc hor), hJ, fun hbelow => ?_⟩
  -- a bounded limit interval: whole-domain convergence
  have hB : Bornology.IsBounded Iinf := isBounded_iff_bddBelow_bddAbove.mpr ⟨hbelow, hbdd⟩
  exact ⟨h₀.convergesWithin_of_bounded hIinf hB isCompact_empty (empty_subset _),
    fun t ht => (htw t ht).convergesWithin_of_bounded hIinf hB isCompact_singleton
      (singleton_subset_iff.mpr t.2),
    fun t htc hor => (htw _ (hlit t htc hor)).convergesWithin_of_bounded hIinf hB
      isCompact_singleton (singleton_subset_iff.mpr (R.subset t.2)),
    fun J hJc hJI hgJ hDJ => (hJ J hJc hJI hgJ hDJ).convergesWithin_of_bounded hIinf hB hJc hJI⟩

/-- **Corrected journal Theorem 7.6 over varying intervals, with uniqueness.** All conclusions of
`exists_futureContinuous_limit_of_varying_intervals` hold, and the limit `R` is unique up to
actual isometry over the WHOLE limit interval: every H-concentrated future-continuous pair `R'`
fully defined over `Iinf`, to which the same subsequence converges on compact time-intervals,
within ANY correspondence, time-wise at every continuity time of `D` and at an attained
supremum, is isometric to `R` by ONE actual almost-always isometry of pairs defined at EVERY time
of `Iinf`, preserving every backward kernel and distinguished probability.

The printed uniqueness clause, which asks nothing at a discontinuous `t_max`, is false (R-D,
claim 1); retaining `t_max ∈ Iinf` restores uniqueness over all of `Iinf`. -/
theorem exists_futureContinuous_limit_of_varying_intervals_unique
    {I : ℕ → Set ℝ} {Iinf : Set ℝ} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
    (hI : ∀ n, (I n).OrdConnected) (hIinf : Iinf.OrdConnected) (hbdd : BddAbove Iinf)
    (hsup : ∀ n, I n ⊆ Iic (sSup Iinf))
    (hmem : ∀ t, t ∈ Iinf ↔ ∀ᶠ n in atTop, t ∈ I n)
    (hr : 0 < r) (hb : ∀ a ∈ Ioc (0 : ℝ) 1, 0 < b a)
    (P : ∀ n, MetricFlowPair.{u} (I n)) (hfull : ∀ n, (P n).IsFullyDefinedOn (I n))
    (hP : ∀ n, (P n).CompactnessBounds (Iinf ∩ {sSup Iinf}) H V b r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Iinf → ℝ,
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
      {t | ¬ ContinuousAt D t}.Countable ∧
      ∃ R : MetricFlowPair.{u} Iinf, R.times = Iinf ∧ R.flow.IsFutureContinuous ∧
        (∀ J ⊆ Iinf, R.CompactnessBounds J H V b r) ∧
        (∀ t : R.times, (ContinuousAt D ⟨t, R.subset t.2⟩ ∨ (t : ℝ) = sSup Iinf) →
          R.conjugate.meanDistance t = D ⟨t, R.subset t.2⟩) ∧
        (∀ t : R.times, (∃ s ∈ Iinf, s < (t : ℝ)) →
          (R.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, R.subset t.2⟩)) ∧
        (∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R o).flow) Iinf,
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
          (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) → (t : ℝ) ∈ C.times none) ∧
          ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C ∅ ∧
          (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
            ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C
              {(t : ℝ)}) ∧
          (∀ t : R.times, R.flow.IsTimeContinuousAt t →
            ((∃ s ∈ Iinf, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, R.subset t.2⟩) →
            ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C
              {(t : ℝ)}) ∧
          (∀ J : Set ℝ, IsCompact J → J ⊆ Iinf →
            (∀ t : Iinf, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
            ContinuousOn D {t | (t : ℝ) ∈ J} →
            ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C J) ∧
          (BddBelow Iinf →
            ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C ∅ ∧
            (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
              ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C {(t : ℝ)}) ∧
            (∀ t : R.times, R.flow.IsTimeContinuousAt t →
              ((∃ s ∈ Iinf, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, R.subset t.2⟩) →
              ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C {(t : ℝ)}) ∧
            ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf →
              (∀ t : Iinf, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
              ContinuousOn D {t | (t : ℝ) ∈ J} →
              ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) C J)) ∧
        ∀ (R' : MetricFlowPair.{u} Iinf) (A' : Set ℝ)
          (C' : MetricFlow.Correspondence.{u, w}
            (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R' o).flow) A'),
          R'.times = Iinf → R'.flow.IsHConcentrated H → R'.flow.IsFutureContinuous →
          (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
            ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R') C'
              {(t : ℝ)}) →
          R.IsAEIsometricOn R' Iinf := by
  obtain ⟨φ, hφ, D, hlim, hDc, R, hR, hRfc, hRb, hRm, hRc, C, hCc, hCs, hCn, hOC₀, hOCt, hOCl,
      hOC, hbelow⟩ :=
    exists_futureContinuous_limit_of_varying_intervals hI hIinf hbdd hsup hmem hr hb P hfull hP
  refine ⟨φ, hφ, D, hlim, hDc, R, hR, hRfc, hRb, hRm, hRc,
    ⟨C, hCc, hCs, hCn, hOC₀, hOCt, hOCl, hOC, hbelow⟩,
    fun R' A' C' hR' hR'H hR'fc h' => ?_⟩
  -- the retained times: continuity times of `D` and the attained supremum
  let T : Set ℝ := {t | ∃ h : t ∈ Iinf, ContinuousAt D ⟨t, h⟩ ∨ t = sSup Iinf}
  have hT : (Iinf \ T).Countable := by
    refine (hDc.image Subtype.val).mono fun t ht => ?_
    obtain ⟨htI, htT⟩ := ht
    refine ⟨⟨t, htI⟩, fun hc => htT ?_, rfl⟩
    exact ⟨htI, Or.inl hc⟩
  have htop' : Iinf ∩ {sSup Iinf} ⊆ T := fun t ht => ⟨ht.1, Or.inr ht.2⟩
  have hfam : ∀ o, (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R o).flow.IsHConcentrated H
    | some n => (hP (φ n)).concentrated
    | none => (hRb ∅ (empty_subset _)).concentrated
  revert C' h'
  rw [← withLimit_varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R R']
  intro C' h'
  exact ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_on
    (I := fun o => o.elim Iinf (I ∘ φ))
    (P := varyingFamily (I := I ∘ φ) (fun n => P (φ n)) R) (T := T) hIinf hfam hR'H
    hR.symm.subset hR'.symm.subset hT htop' (fun _ _ _ => hRfc _) (fun _ _ _ => hR'fc _)
    (fun t ht => hOCt ⟨t, ht.1⟩ (by
      obtain ⟨_, hg⟩ := ht.2
      exact hg))
    (fun t ht => h' ⟨t, ht.1⟩ (by
      obtain ⟨_, hg⟩ := ht.2
      exact hg))

end Bamler.MetricFlowPair
