/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairVaryingTimewiseUniqueness
import RicciFlow.Bamler.MetricFlow.PairFutureContinuousUniqueness
import RicciFlow.Bamler.MetricFlow.PairRestrictedTimeContinuity
import RicciFlow.Bamler.MetricFlow.PairVaryingSubsequence
/-!
# A continuous time-wise limit: uniform convergence and agreement with the future-continuous limit

The sentence after journal Theorem 7.7 (Inventiones 2023, p. 1225; arXiv l. 4265-4266 of the
pinned TeX, after `Thm_compactness_CF_conv_timewise`) says, in substance: if `X^∞` is continuous,
then the limits of Theorems 7.6 and 7.7 agree, and the F-convergence is uniform over every compact
time-interval. This module proves it over varying intervals, under exactly the hypotheses of the
varying-interval Theorem 7.7 (`exists_timewise_limit_of_varying_intervals_unique`).

* `exists_timewise_limit_of_varying_intervals_agree` (the headline): all conclusions of the
  varying-interval Theorem 7.7 with uniqueness, together with: the limit mean `D` is the pointwise
  limit of the original means, the limit flow `Q` is continuous exactly when `D` is (journal
  Theorem 4.9), and if `Q` is continuous then
  (a) the convergence is uniform over EVERY compact `J ⊆ I^∞` (and holds in the whole-domain sense
  if `I^∞` is bounded below), and
  (b) `Q` is future continuous, lies in `F^J_{I^∞}(H, V, b, r)` for every `J ⊆ I^∞`, and is
  isometric at EVERY time to every H-concentrated future-continuous limit fully defined over `I^∞`
  of the same subsequence or of a further one, converging time-wise on a co-countable set of
  times retaining an attained supremum.
* `exists_timewise_and_futureContinuous_limit_of_varying_intervals` (the common-subsequence
  form): if the limit `Q` of Theorem 7.7 is continuous, then `Q`, with the SAME subsequence `φ`,
  limit mean `D` and correspondence `C`, satisfies every conclusion of the corrected Theorem 7.6
  (`exists_futureContinuous_limit_of_varying_intervals`), in its order.

The identification in (b) is a private specialization of the uniqueness engine of the corrected
Theorem 7.6 (`ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_on`): continuity of the limit
supplies its future continuity, and its time-wise convergence at every time covers any retained
set. Subsequences of the sources are handled by `varyingReindex` and
`ConvergesWithinOnCompacts.varyingSubsequence` (module `PairVaryingSubsequence`).

Reading of the source. "`X^∞` is continuous" is journal Definition 4.7 at every time for the
limit flow of Theorem 7.7 (`Q.flow.IsTimeContinuous`); by Theorem 4.9 it is equivalent to
continuity of `D`. "The limits agree" is clause (b) together with the common-subsequence form.
The competitor class of (b) contains every limit of the corrected Theorem 7.6 along the same
subsequence or a further one: such a limit converges time-wise at the continuity times of its
limit mean and at an attained supremum, a co-countable set
(`exists_futureContinuous_limit_of_varying_intervals_unique`). With `ψ = id`, `R = Q` and
`T = I^∞`, clause (b) also records that `Q` itself is in that class.

Two remarks on the formal setting. The hypothesis is placed on the limit of Theorem 7.7, as in
the source. Continuity of the limit of Theorem 7.6 would not suffice at a least time where the
original means jump: there the future-continuous limit can be continuous at every time while
the time-wise limit is not, and the two are not isometric (P-L's fixture
`PLLeastJump.continuous_futureContinuous_limit_disagrees`,
the project notes). Under the hypothesis, the two
limits exist along ONE subsequence with no further assumption: `Q` itself is a limit of the
corrected Theorem 7.6 along `φ` (the common-subsequence form). Clause (b) also admits a further
subsequence `ψ` so that it covers re-invoking the corrected Theorem 7.6 on `P ∘ φ`, which returns
a limit along some `φ ∘ ψ`. Only that re-invocation needs more: the interval condition along `φ`,
`t ∈ I^∞ ↔ ∀ᶠ n, t ∈ I (φ n)`, which is not inherited by subsequences in general. For `I n = [0, 1]`
at even `n` and `I n = [1/2, 1]` at odd `n` the condition holds with `I^∞ = [1/2, 1]`, and it fails
along the even indices at `t = 0` (R-L's counterexample, namespace `RLInherit` in the same
fixtures).
-/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
universe u v w

section Identification
variable {I : Option ℕ → Set ℝ}

/-- **A continuous time-wise limit is the future-continuous limit.** Let the same actual
H-concentrated sources converge on compact time-intervals, over an interval limit domain, to
`P none` within `C₁`, time-wise at EVERY limit time, and to `R` within `C₂`, where `R` is
H-concentrated, future continuous and fully defined over the limit interval, and the second
convergence is time-wise at every time of a set `T` containing all but countably many limit times
and an attained supremum. If `P none` is time continuous (journal Definition 4.7 at every time),
then ONE actual almost-always isometry of `P none` and `R`, preserving every backward kernel and
every distinguished probability, is defined at EVERY time of the limit interval.

This is `ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_on`: continuity gives future
continuity of `P none`, and `P none` is fully defined because it converges time-wise there. -/
private theorem ConvergesWithinOnCompacts.isAEIsometricOn_of_isTimeContinuous
    {P : ∀ o, MetricFlowPair.{u} (I o)} {R : MetricFlowPair.{u} (I none)} {A₁ A₂ T : Set ℝ}
    {C₁ : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A₁}
    {C₂ : MetricFlow.Correspondence.{u, w} (fun o => (withLimit P R o).flow) A₂} {H : NNReal}
    (hI : (I none).OrdConnected) (hP : ∀ o, (P o).flow.IsHConcentrated H)
    (hR : R.flow.IsHConcentrated H) (hRt : I none ⊆ R.times)
    (hc : (P none).flow.IsTimeContinuous) (hRfc : R.flow.IsFutureContinuous)
    (hT : (I none \ T).Countable) (htop : I none ∩ {sSup (I none)} ⊆ T)
    (h₁ : ∀ t ∈ I none, ConvergesWithinOnCompacts P C₁ {t})
    (h₂ : ∀ t ∈ I none ∩ T, ConvergesWithinOnCompacts (withLimit P R) C₂ {t}) :
    (P none).IsAEIsometricOn R (I none) :=
  ConvergesWithinOnCompacts.isAEIsometricOn_of_timewise_on hI hP hR
    (fun t ht => (h₁ t ht).mem_times ht) hRt hT htop
    (fun _ _ _ => MetricFlow.IsTimeContinuousAt.future _ _ (hc _)) (fun _ _ _ => hRfc _)
    (fun t ht => h₁ t ht.1) h₂

end Identification

/-- **Journal Theorem 7.7 over varying intervals with a continuous limit: uniform convergence and
agreement with the future-continuous limit.** All conclusions of
`exists_timewise_limit_of_varying_intervals_unique` (in its order), and moreover:

* the limit mean `D` is the pointwise limit of the original means along the subsequence;
* the limit flow is continuous (journal Definition 4.7 at every time) exactly when `D` is
  continuous (journal Theorem 4.9);
* if the limit flow is continuous, then
  (a) the convergence on compact time-intervals retains EVERY compact `J ⊆ Iinf`, that is, it is
  uniform over every compact time-interval, and if `Iinf` is bounded below it also holds in the
  whole-domain sense of Definition 6.1;
  (b) `Q` is future continuous and lies in `F^J_{Iinf}(H, V, b, r)` for every `J ⊆ Iinf`, and for
  every further subsequence `ψ` (`ψ = id` included), every H-concentrated future-continuous pair
  `R` fully defined over `Iinf` to which `P ∘ φ ∘ ψ` converges on compact time-intervals, in ANY
  correspondence, time-wise at every time of a set `T` containing all but countably many times
  of `Iinf` and an attained supremum, is isometric to `Q` at EVERY time of `Iinf`.

Every limit of the corrected Theorem 7.6 (`exists_futureContinuous_limit_of_varying_intervals`)
along `φ ∘ ψ` is such an `R`, with `T` the continuity times of its limit mean together with an
attained supremum; so the limits of Theorems 7.6 and 7.7 agree. With `ψ = id`, `R = Q` and
`T = Iinf`, clause (b) also shows that `Q` is itself such a future-continuous limit. -/
theorem exists_timewise_limit_of_varying_intervals_agree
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
          ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) ∧
      (∀ (Q' : MetricFlowPair.{u} Iinf) {A' : Set ℝ}
        (C' : MetricFlow.Correspondence.{u, w}
          (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q' o).flow) A'),
        Q'.flow.IsHConcentrated H →
        (∀ t ∈ Iinf, ConvergesWithinOnCompacts
          (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q') C' {t}) →
        Q.IsAEIsometricOn Q' Iinf) ∧
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
      (Q.flow.IsTimeContinuous ↔ Continuous D) ∧
      (Q.flow.IsTimeContinuous →
        (∀ J : Set ℝ, IsCompact J → J ⊆ Iinf →
          ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) ∧
        (BddBelow Iinf → ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf →
          ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) ∧
        Q.flow.IsFutureContinuous ∧ (∀ J ⊆ Iinf, Q.CompactnessBounds J H V b r) ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (R : MetricFlowPair.{u} Iinf) (T : Set ℝ) {A' : Set ℝ}
          (C' : MetricFlow.Correspondence.{u, w}
            (fun o => (varyingFamily (I := I ∘ φ ∘ ψ) (fun n => P (φ (ψ n))) R o).flow) A'),
          R.times = Iinf → R.flow.IsHConcentrated H → R.flow.IsFutureContinuous →
          (Iinf \ T).Countable → Iinf ∩ {sSup Iinf} ⊆ T →
          (∀ t ∈ Iinf ∩ T, ConvergesWithinOnCompacts
            (varyingFamily (I := I ∘ φ ∘ ψ) (fun n => P (φ (ψ n))) R) C' {t}) →
          Q.IsAEIsometricOn R Iinf) := by
  obtain ⟨φ, hφ, Q, hQ, hQb, hQe, D, hQm, C, hCc, hCs, hCn, h0, h1, hJ, hB, huniq⟩ :=
    exists_timewise_limit_of_varying_intervals_unique.{u, w} hI hIinf hbdd hsup hmem hr hb P
      hfull hP
  have hmem' : ∀ t ∈ Iinf, ∀ᶠ n in atTop, t ∈ I n := fun t ht => (hmem t).mp ht
  have hfin (t : Q.times) : Q.conjugate.variance t ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQb.variance_le hIinf hbdd t)
  -- the limit mean is the pointwise limit of the original means (time-wise convergence)
  have hlim (t : Iinf) : Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t)) := by
    have htQ : (t : ℝ) ∈ Q.times := hQ.symm.subset t.2
    have h : Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop
        (𝓝 (Q.conjugate.meanDistance ⟨t, htQ⟩)) :=
      (h1 t t.2).tendsto_meanDistanceAt ⟨t, htQ⟩ (mem_singleton _)
        ((hφ.tendsto_atTop.eventually
          (eventually_variance_le_of_varying hI hbdd hsup hmem' P hfull hP t.2)).mono
          fun n hn _ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn.choose_spec)
        (hfin _)
    rwa [hQm] at h
  -- journal Theorem 4.9 for the limit: continuity of the flow is continuity of `D`
  have hiff : Q.flow.IsTimeContinuous ↔ Continuous D := by
    refine ⟨fun hc => ?_, fun hD t => ?_⟩
    · have h := continuousOn_of_restrict_isTimeContinuous Q (subset_refl Q.times) hfin D hQm
        (MetricFlow.IsTimeContinuous.restrict Q.flow hc (subset_refl Q.times))
      refine continuousOn_univ.mp (h.mono fun s _ => ?_)
      change (s : ℝ) ∈ Q.times
      rw [hQ]
      exact s.2
    · have hcont : Continuous fun s : Q.times => Q.conjugate.meanDistance s := by
        simp only [hQm]
        exact hD.comp (continuous_inclusion Q.subset)
      exact Q.flow.isTimeContinuousAt_of_fullSupport_conjugateHeatFlow hQb.concentrated
        Q.conjugate t hfin (Q.fullSupport t) hcont.continuousAt
  refine ⟨φ, hφ, Q, hQ, hQb, hQe, D, hQm, C, hCc, hCs, hCn, h0, h1, hJ, hB, huniq, hlim, hiff,
    fun hc => ?_⟩
  -- (a): the restricted limit flow is continuous on every `J`, so `D` is continuous along `J`
  have hall (J : Set ℝ) (hJc : IsCompact J) (hJI : J ⊆ Iinf) :
      ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J :=
    hJ J hJc hJI (continuousOn_of_restrict_isTimeContinuous Q (hJI.trans hQ.symm.subset) hfin D
      hQm (MetricFlow.IsTimeContinuous.restrict Q.flow hc _))
  refine ⟨hall, fun hbelow J hJc hJI => (hall J hJc hJI).convergesWithin_of_bounded hIinf
      (isBounded_iff_bddBelow_bddAbove.mpr ⟨hbelow, hbdd⟩) hJc hJI,
    fun t => MetricFlow.IsTimeContinuousAt.future _ _ (hc t),
    fun J hJI => hQb.mono hIinf hbdd hJI, ?_⟩
  -- (b): the identification, along a further subsequence
  intro ψ hψ R T A' C' hR hRH hRfc hT htop h'
  have hfam : ∀ o,
      (varyingFamily (I := I ∘ φ ∘ ψ) (fun n => P (φ (ψ n))) Q o).flow.IsHConcentrated H
    | some n => (hP (φ (ψ n))).concentrated
    | none => hQb.concentrated
  revert C' h'
  rw [← withLimit_varyingFamily (I := I ∘ φ ∘ ψ) (fun n => P (φ (ψ n))) Q R]
  intro C' h'
  exact ConvergesWithinOnCompacts.isAEIsometricOn_of_isTimeContinuous (C₁ := varyingReindex C ψ)
    hIinf hfam hRH hR.symm.subset hc hRfc hT htop
    (fun t ht => (h1 t ht).varyingSubsequence hψ.tendsto_atTop) h'

/-- **The common-subsequence form: a continuous time-wise limit is a future-continuous limit along
the same subsequence.** Under the hypotheses of the varying-interval Theorem 7.7, after passing to
ONE subsequence `φ` there are the time-wise limit `Q` over `Iinf` (fully defined, in the fixed and
printed classes, with mean `D`, the pointwise limit of the original means; `Q` is continuous
exactly when `D` is) and ONE complete separable correspondence `C`, in which the convergence on
compact time-intervals is normal and time-wise at every limit time. If `Q` is continuous, then
`φ`, `D`, `Q` and `C` satisfy EVERY conclusion of the corrected Theorem 7.6 over varying intervals
(`exists_futureContinuous_limit_of_varying_intervals`), in its order, with `R = Q`.

So, when the limit of Theorem 7.7 is continuous, the two theorems are realized by one limit along
one subsequence, in one correspondence; no condition on subsequences of the intervals is needed.
By clause (b) of `exists_timewise_limit_of_varying_intervals_agree` (with `ψ = id`), every
competitor in the uniqueness clause of the corrected Theorem 7.6 along `φ` is isometric to `Q`. -/
theorem exists_timewise_and_futureContinuous_limit_of_varying_intervals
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
      (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
      (Q.flow.IsTimeContinuous ↔ Continuous D) ∧
    ∃ C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q o).flow) Iinf,
      (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
      C.times none = Iinf ∧
      ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
      (∀ t ∈ Iinf,
        ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {t}) ∧
      (Q.flow.IsTimeContinuous →
        (∀ t : Iinf, Tendsto (fun n => (P (φ n)).meanDistanceAt t) atTop (𝓝 (D t))) ∧
        {t | ¬ ContinuousAt D t}.Countable ∧
        Q.times = Iinf ∧ Q.flow.IsFutureContinuous ∧
        (∀ J ⊆ Iinf, Q.CompactnessBounds J H V b r) ∧
        (∀ t : Q.times, (ContinuousAt D ⟨t, Q.subset t.2⟩ ∨ (t : ℝ) = sSup Iinf) →
          Q.conjugate.meanDistance t = D ⟨t, Q.subset t.2⟩) ∧
        (∀ t : Q.times, (∃ s ∈ Iinf, s < (t : ℝ)) →
          (Q.flow.IsTimeContinuousAt t ↔ ContinuousAt D ⟨t, Q.subset t.2⟩)) ∧
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) → (t : ℝ) ∈ C.times none) ∧
        ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
        (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
          ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C
            {(t : ℝ)}) ∧
        (∀ t : Q.times, Q.flow.IsTimeContinuousAt t →
          ((∃ s ∈ Iinf, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, Q.subset t.2⟩) →
          ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C
            {(t : ℝ)}) ∧
        (∀ J : Set ℝ, IsCompact J → J ⊆ Iinf →
          (∀ t : Iinf, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
          ContinuousOn D {t | (t : ℝ) ∈ J} →
          ConvergesWithinOnCompacts (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J) ∧
        (BddBelow Iinf →
          ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C ∅ ∧
          (∀ t : Iinf, (ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
            ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {(t : ℝ)}) ∧
          (∀ t : Q.times, Q.flow.IsTimeContinuousAt t →
            ((∃ s ∈ Iinf, s < (t : ℝ)) ∨ ContinuousAt D ⟨t, Q.subset t.2⟩) →
            ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C {(t : ℝ)}) ∧
          ∀ J : Set ℝ, IsCompact J → J ⊆ Iinf →
            (∀ t : Iinf, (t : ℝ) ∈ J → ContinuousAt D t ∨ (t : ℝ) = sSup Iinf) →
            ContinuousOn D {t | (t : ℝ) ∈ J} →
            ConvergesWithin (varyingFamily (I := I ∘ φ) (fun n => P (φ n)) Q) C J)) := by
  obtain ⟨φ, hφ, Q, hQ, hQb, hQe, D, hQm, C, hCc, hCs, hCn, h0, h1, hJ, hB, -, hlim, hiff,
      hcont⟩ :=
    exists_timewise_limit_of_varying_intervals_agree.{u, u} hI hIinf hbdd hsup hmem hr hb P
      hfull hP
  refine ⟨φ, hφ, Q, hQ, hQb, hQe, D, hQm, hlim, hiff, C, hCc, hCs, hCn, h0, h1,
    fun hc => ?_⟩
  obtain ⟨-, -, hQfc, hQJ, -⟩ := hcont hc
  have hD : Continuous D := hiff.mp hc
  refine ⟨hlim, countable_empty.mono fun t ht => absurd hD.continuousAt ht, hQ, hQfc, hQJ,
    fun t _ => hQm t, fun t _ => iff_of_true (hc t) hD.continuousAt, hCc, hCs,
    fun t _ => hCn.symm.subset t.2, h0, fun t _ => h1 t t.2, fun t _ _ => h1 t (Q.subset t.2),
    fun J hJc hJI _ hDJ => hJ J hJc hJI hDJ, fun hbelow => ?_⟩
  obtain ⟨hB₀, hB₁, hBJ⟩ := hB hbelow
  exact ⟨hB₀, fun t _ => hB₁ t t.2, fun t _ _ => hB₁ t (Q.subset t.2),
    fun J hJc hJI _ hDJ => hBJ J hJc hJI hDJ⟩

end Bamler.MetricFlowPair
