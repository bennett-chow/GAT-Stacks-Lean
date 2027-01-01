/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowWeakConvergenceOnCompacts
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.MetricFlow.SupportApproximation
/-! # Claim 9.23.1 in the setting of Section 9.4

Journal Claim 9.23.1 (Bamler, *Compactness theory of the space of super Ricci flows*, proof of
Lemma 9.23, arXiv v2 `Cl_CHF_W1_conv`) in the standing assumptions `SmoothConvergence.Setting` of
Section 9.4, where the pairs converge within the correspondence on compact time-intervals,
time-wise on `J`:

- conjugate heat flows on downward-closed truncations converging within the correspondence on
  compact time-intervals (journal Definition 6.7) converge weakly, after embedding, at every time
  `t₀ ∈ J` of the limit truncation after which the truncation continues; if the limit flow has
  finite first moments after `t₀`, they converge in the primal `W₁` distance of the ambient slice
  (`Setting.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts`,
  `Setting.eventually_wassersteinOnePrimal_le_of_conjugateFlowConvergesWithinOnCompacts`);
- for points `x_i → x_∞` within the correspondence (journal Definition 6.10, uniformly over any
  set `J₀`; the form `Witness.converges` of Definition 9.20), the conjugate heat kernels
  `ν^i_{x_i; t₀}` converge to `ν^∞_{x_∞; t₀}` weakly and in `W₁` at every `t₀ ∈ J ∩ I^∞` with
  `t₀ < t(x_∞)`; the moments come from `H`-concentration
  (`Setting.tendsto_integral_kernel_of_pointConvergesWithin`,
  `Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`,
  `Witness.eventually_wassersteinOnePrimal_kernel_le`).

The paper states Claim 9.23.1 at every time of the interval outside the null set `E_∞` of times at
which the convergence of the pairs is not time-wise along the subsequence chosen at the start of
the proof of Lemma 9.23. The statements above are at the times of `J`, at which the convergence
is time-wise by assumption, without a subsequence. The paper's form follows from journal
Lemma 6.3 (`ConvergesWithinOnCompacts.exists_subsequence_timewise`): the standing assumptions pass
to the subsequence with time-wise set `J ∪ {t₀}` (`Setting.subsequence`), and so does the
convergence of points (`Correspondence.PointConvergesWithin.comp_strictMono`), which gives
`Setting.exists_subseq_tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts` and
`Setting.exists_subseq_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin`.

The times are strictly before the terminal time of the conjugate flows: Theorem 6.15(b) fails at a
greatest limit time (INVENTORY row Thm 6.15), and the conjugate heat kernels based at `x_i` live on
the open pasts of `t(x_i)` in Definition 6.10.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
universe u v
noncomputable section

namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- **Convergence of points within a correspondence passes to subsequences** (journal
Definition 6.10): if `x_i → x_∞` within `C`, uniformly over `J₀`, then `x_{κ(i)} → x_∞` within the
reindexed correspondence, uniformly over `J₀`, for every strictly monotone `κ`. -/
theorem PointConvergesWithin.comp_strictMono {C : Correspondence.{u, v} F A} {T : ∀ o, I o}
    {x : ∀ o, (F o).Slice (T o)} {J₀ : Set ℝ} (hx : C.PointConvergesWithin T x J₀) {κ : ℕ → ℕ}
    (hκ : StrictMono κ) :
    (C.reindex (Option.map κ)).PointConvergesWithin (fun o => T (o.map κ))
      (fun o => x (o.map κ)) J₀ := by
  obtain ⟨hT, hμ⟩ := (pointConvergesWithin_iff C T x J₀).mp hx
  exact (pointConvergesWithin_iff _ _ _ J₀).mpr
    ⟨hT.comp hκ.tendsto_atTop, fun a b hab => (hμ a b hab).comp_strictMono hκ⟩

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlow.SmoothConvergence
open MetricFlowPair MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}

/-- In the setting of Section 9.4, a time of an order-connected limit truncation with a later time
of the truncation starts a window `[t₀, b]`, `t₀ < b`, inside the truncation. -/
theorem exists_lt_window_of_ordConnected {S : Set ℝ} (hSc : S.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ S)
    (hlater : ∃ s ∈ S, t₀ < s) : ∃ b, t₀ < b ∧ Icc t₀ b ⊆ S := by
  obtain ⟨s, hs, hts⟩ := hlater
  exact ⟨s, hts, hSc.out ht₀ hs⟩

/-- **Journal Claim 9.23.1, weak convergence, in the setting of Section 9.4**: conjugate heat
flows on downward-closed truncations that converge within the correspondence on compact
time-intervals (journal Definition 6.7) converge weakly, after embedding, at every time
`t₀ ∈ J` of an order-connected limit truncation that is followed by a later time of the
truncation: every `[0,1]`-valued Lipschitz test has converging integrals. -/
theorem Setting.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts
    (hset : Setting P C J H) {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : C.ConjugateFlowConvergesWithinOnCompacts S hS μ J₀) (hSc : (S none).OrdConnected)
    {t₀ : ℝ} (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (hlater : ∃ s ∈ S none, t₀ < s)
    (hA : t₀ ∈ A) (f : C.Space ⟨t₀, hA⟩ →ᵇ ℝ) {L : ℝ≥0} (hfL : LipschitzWith L f)
    (hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          |∫ y, f (C.embedding (some n) ⟨t₀, hc.1⟩ y)
              ∂((μ (some n)).probability ⟨t₀, hn⟩).toMeasure -
            ∫ y, f (C.embedding none ⟨t₀, hc.2⟩ y)
              ∂((μ none).probability ⟨t₀, ht₀S⟩).toMeasure| ≤ ε := by
  obtain ⟨b, ht₀b, hb⟩ := exists_lt_window_of_ordConnected hSc ht₀S hlater
  exact hset.converges.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts
    (hset.ordConnected none) hS hdown hμ ht₀J ht₀S ht₀b hb hA f hfL hf01

/-- **Journal Claim 9.23.1, `W₁` convergence, in the setting of Section 9.4**: under the
hypotheses of `Setting.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts`, if the limit
conjugate heat flow has finite first moment at the times of the truncation after `t₀`, the
embedded probabilities at `t₀` converge in the primal `W₁` distance of the ambient slice. -/
theorem Setting.eventually_wassersteinOnePrimal_le_of_conjugateFlowConvergesWithinOnCompacts
    (hset : Setting P C J H) {S : Option ℕ → Set ℝ} (hS : ∀ o, S o ⊆ (P o).times)
    (hdown : ∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o)
    {μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow} {J₀ : Set ℝ}
    (hμ : C.ConjugateFlowConvergesWithinOnCompacts S hS μ J₀) (hSc : (S none).OrdConnected)
    {t₀ : ℝ} (ht₀J : t₀ ∈ J) (ht₀S : t₀ ∈ S none) (hlater : ∃ s ∈ S none, t₀ < s)
    (hmom : ∀ t (ht : t ∈ S none), t₀ < t →
      ∃ x₀ : ((P none).flow.restrict (hS none)).Slice ⟨t, ht⟩,
        wassersteinOnePrimal ((μ none).probability ⟨t, ht⟩)
          (Measure.dirac x₀).toProbabilityMeasure ≠ ∞) :
    (∀ᶠ n in atTop, t₀ ∈ S (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some n))
        (hc : t₀ ∈ C.commonTimes (some n) none),
          wassersteinOnePrimal
            (((μ (some n)).probability ⟨t₀, hn⟩).map (C.embedding (some n) ⟨t₀, hc.1⟩))
            (((μ none).probability ⟨t₀, ht₀S⟩).map (C.embedding none ⟨t₀, hc.2⟩)) ≤ ε := by
  obtain ⟨b, ht₀b, hb⟩ := exists_lt_window_of_ordConnected hSc ht₀S hlater
  exact hset.converges.eventually_wassersteinOnePrimal_le_of_onCompacts (hset.ordConnected none)
    hS hdown hμ ht₀J ht₀S ht₀b hb fun t ht h₁ _ => hmom t ht h₁

/-- In the setting of Section 9.4 the kernel flows of Definition 6.10 at a limit time `T none`
live on the order-connected open past `I^∞ ∩ (-∞, T none)`; a time `t₀ ∈ I^∞` before `T none`
starts a window inside it. -/
theorem Setting.exists_window_kernel (hset : Setting P C J H) {T : ∀ o, (P o).times} {t₀ : ℝ}
    (ht₀I : t₀ ∈ I none) (ht₀T : t₀ < T none) :
    ∃ b, t₀ < b ∧ Icc t₀ b ⊆ (P none).times ∩ Iio (T none : ℝ) := by
  have htimes : (P none).times = I none := (P none).subset.antisymm (hset.fullyDefined none)
  have ht₀P : t₀ ∈ (P none).times := by rw [htimes]; exact ht₀I
  refine ⟨(t₀ + T none) / 2, by linarith, fun s hs => ⟨?_, ?_⟩⟩
  · exact (hset.ordConnected_times none).out ht₀P (T none).2
      ⟨hs.1, hs.2.trans (by linarith)⟩
  · exact mem_Iio.mpr (hs.2.trans_lt (by linarith))

/-- **Journal Claim 9.23.1 for conjugate heat kernels, weak convergence**: in the setting of
Section 9.4, let points `x_i ∈ X^i_{T_i}` converge within the correspondence to `x_∞ ∈ X^∞_{T_∞}`
(journal Definition 6.10, uniformly over any set `J₀`). At every `t₀ ∈ J ∩ I^∞` with `t₀ < T_∞`
(time-wise convergence of the pairs at `t₀`), eventually `t₀ < T_i` and `t₀` is embedded, and the
embedded conjugate heat kernels `ν^i_{x_i; t₀}` converge weakly to the embedded `ν^∞_{x_∞; t₀}`. -/
theorem Setting.tendsto_integral_kernel_of_pointConvergesWithin (hset : Setting P C J H)
    {T : ∀ o, (P o).times} {x : ∀ o, (P o).flow.Slice (T o)} {J₀ : Set ℝ}
    (hx : C.PointConvergesWithin T x J₀) {t₀ : ℝ} (ht₀J : t₀ ∈ J) (ht₀I : t₀ ∈ I none)
    (ht₀T : t₀ < T none) (hA : t₀ ∈ A) (f : C.Space ⟨t₀, hA⟩ →ᵇ ℝ) {L : ℝ≥0}
    (hfL : LipschitzWith L f) (hf01 : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ n in atTop, t₀ < T (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (hc : t₀ ∈ C.commonTimes (some n) none)
        (hn : t₀ < T (some n)),
          |∫ y, f (C.embedding (some n) ⟨t₀, hc.1⟩ y)
              ∂((P (some n)).flow.kernelProbability ⟨t₀, C.subset_domain _ hc.1⟩ (T (some n))
                hn.le (x (some n))).toMeasure -
            ∫ y, f (C.embedding none ⟨t₀, hc.2⟩ y)
              ∂((P none).flow.kernelProbability ⟨t₀, C.subset_domain _ hc.2⟩ (T none)
                ht₀T.le (x none)).toMeasure| ≤ ε := by
  obtain ⟨-, hμ⟩ := (pointConvergesWithin_iff C T x J₀).mp hx
  obtain ⟨b, ht₀b, hb⟩ := hset.exists_window_kernel ht₀I ht₀T
  have h := hset.converges.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts
    (hset.ordConnected none) (S := fun o => (P o).times ∩ Iio (T o : ℝ))
    (fun _ => inter_subset_left) (fun _ _ hs _ ht hst => ⟨hs, hst.trans_lt ht.2⟩) hμ ht₀J
    (hb (left_mem_Icc.mpr ht₀b.le)) ht₀b hb hA f hfL hf01
  refine ⟨h.1.mono fun n hn => ⟨hn.1.2, hn.2⟩, fun ε hε => (h.2 ε hε).mono fun n hn hc ht => ?_⟩
  exact hn ⟨C.subset_domain _ hc.1, ht⟩ hc

/-- **Journal Claim 9.23.1 for conjugate heat kernels, `W₁` convergence**: in the setting of
Section 9.4, let points `x_i ∈ X^i_{T_i}` converge within the correspondence to `x_∞ ∈ X^∞_{T_∞}`
(journal Definition 6.10, uniformly over any set `J₀`). At every `t₀ ∈ J ∩ I^∞` with `t₀ < T_∞`
(time-wise convergence of the pairs at `t₀`), eventually `t₀ < T_i` and `t₀` is embedded, and the
embedded conjugate heat kernels `ν^i_{x_i; t₀}` converge to the embedded `ν^∞_{x_∞; t₀}` in the
primal `W₁` distance of the ambient slice. The first moments are finite by `H`-concentration. -/
theorem Setting.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin
    (hset : Setting P C J H) {T : ∀ o, (P o).times} {x : ∀ o, (P o).flow.Slice (T o)}
    {J₀ : Set ℝ} (hx : C.PointConvergesWithin T x J₀) {t₀ : ℝ} (ht₀J : t₀ ∈ J) (ht₀I : t₀ ∈ I none)
    (ht₀T : t₀ < T none) :
    (∀ᶠ n in atTop, t₀ < T (some n) ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hc : t₀ ∈ C.commonTimes (some n) none)
        (hn : t₀ < T (some n)),
          wassersteinOnePrimal
            (((P (some n)).flow.kernelProbability ⟨t₀, C.subset_domain _ hc.1⟩ (T (some n))
              hn.le (x (some n))).map (C.embedding (some n) ⟨t₀, hc.1⟩))
            (((P none).flow.kernelProbability ⟨t₀, C.subset_domain _ hc.2⟩ (T none) ht₀T.le
              (x none)).map (C.embedding none ⟨t₀, hc.2⟩)) ≤ ε := by
  obtain ⟨-, hμ⟩ := (pointConvergesWithin_iff C T x J₀).mp hx
  obtain ⟨b, ht₀b, hb⟩ := hset.exists_window_kernel ht₀I ht₀T
  have h := hset.converges.eventually_wassersteinOnePrimal_le_of_onCompacts
    (hset.ordConnected none) (S := fun o => (P o).times ∩ Iio (T o : ℝ))
    (fun _ => inter_subset_left) (fun _ _ hs _ ht hst => ⟨hs, hst.trans_lt ht.2⟩) hμ ht₀J
    (hb (left_mem_Icc.mpr ht₀b.le)) ht₀b hb fun t ht _ _ => by
      obtain ⟨y⟩ := ((P none).flow.kernelProbability ⟨t, ht.1⟩ (T none) ht.2.le
        (x none)).nonempty
      exact ⟨y, (P none).flow.wassersteinOnePrimal_kernel_dirac_ne_top (hset.hConcentrated none)
        ⟨t, ht.1⟩ (T none) ht.2.le (x none) y⟩
  refine ⟨h.1.mono fun n hn => ⟨hn.1.2, hn.2⟩, fun ε hε => (h.2 ε hε).mono fun n hn hc ht => ?_⟩
  exact hn ⟨C.subset_domain _ hc.1, ht⟩ hc

/-- **Journal Claim 9.23.1 for the witness points of Definition 9.20**: in the setting of
Section 9.4, for a witness `x_i → x_∞` of smooth convergence at `x_∞` (with any time-wise set
`J₀` of its point convergence), at every `t₀ ∈ J ∩ I^∞` with `t₀ < t(x_∞)` the embedded conjugate
heat kernels `ν^i_{x_i; t₀}` converge to the embedded `ν^∞_{x_∞; t₀}` in the primal `W₁`
distance of the ambient slice. -/
theorem Witness.eventually_wassersteinOnePrimal_kernel_le (hset : Setting P C J H)
    {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
    {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime} {J₀ : Set ℝ}
    (w : Witness C J₀ hI hIn hcompat xInf) {t₀ : ℝ} (ht₀J : t₀ ∈ J) (ht₀I : t₀ ∈ I none)
    (ht₀T : t₀ < xInf.time) :
    (∀ᶠ n in atTop, t₀ < (w.point n).time ∧ t₀ ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hc : t₀ ∈ C.commonTimes (some n) none)
        (hn : t₀ < (w.point n).time),
          wassersteinOnePrimal
            (((P (some n)).flow.kernelProbability ⟨t₀, C.subset_domain _ hc.1⟩ (w.point n).time
              hn.le (w.point n).point).map (C.embedding (some n) ⟨t₀, hc.1⟩))
            (((P none).flow.kernelProbability ⟨t₀, C.subset_domain _ hc.2⟩ xInf.time ht₀T.le
              xInf.point).map (C.embedding none ⟨t₀, hc.2⟩)) ≤ ε :=
  hset.eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin w.converges ht₀J ht₀I
    ht₀T

/-- **The standing assumptions of Section 9.4 pass to a subsequence with an enlarged time-wise
set**: if the subsequence `κ` of the pairs converges within the reindexed correspondence on
compact time-intervals, time-wise on `J ∪ {t₀}` (as journal Lemma 6.3,
`ConvergesWithinOnCompacts.exists_subsequence_timewise`, provides at every `t₀` outside a null
set), then the subsequence satisfies the standing assumptions with time-wise set `J ∪ {t₀}`. -/
theorem Setting.subsequence (hset : Setting P C J H) {κ : ℕ → ℕ} {t₀ : ℝ}
    (hconv : ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ))
      (J ∪ {t₀})) :
    Setting (fun o => P (o.map κ)) (C.reindex (Option.map κ)) (J ∪ {t₀}) H where
  ordConnected _ := hset.ordConnected _
  fullyDefined _ := hset.fullyDefined _
  almostAlwaysIntrinsic n := hset.almostAlwaysIntrinsic (κ n)
  hConcentrated _ := hset.hConcentrated _
  leftOpen _ := hset.leftOpen _
  ambient := hset.ambient
  converges := hconv
  terminal tm htm := ⟨Or.inl (hset.terminal tm htm).1, fun _ h => (hset.terminal tm htm).2 _ h⟩

/-- **The subsequence and the null set `E_∞` of the proof of journal Lemma 9.23**: in the setting
of Section 9.4, after passing to one subsequence `κ` there is a null set `E` such that, at every
`t₀ ∈ I^∞ \ E`, the subsequence satisfies the standing assumptions with time-wise set `J ∪ {t₀}`
(journal Lemma 6.3 and `Setting.subsequence`). -/
theorem Setting.exists_subsequence (hset : Setting P C J H) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ E : Set ℝ, volume E = 0 ∧ ∀ t₀ ∈ I none \ E,
      Setting (fun o => P (o.map κ)) (C.reindex (Option.map κ)) (J ∪ {t₀}) H := by
  obtain ⟨κ, hκ, E, -, -, -, hEnull, -, -, htw⟩ :=
    hset.converges.exists_subsequence_timewise (hset.ordConnected none)
  exact ⟨κ, hκ, ⋂ N, E N, hEnull, fun t₀ ht₀ => hset.subsequence (htw t₀ ht₀)⟩

/-- **Journal Claim 9.23.1, weak convergence, in the paper's form with the null set `E_∞`**: in
the setting of Section 9.4, after passing to one subsequence `κ` there is a null set `E` such
that all conjugate heat flows on downward-closed truncations that converge within the
correspondence on compact time-intervals (journal Definition 6.7) converge weakly along `κ`, after
embedding, at every time `t₀ ∈ I^∞ \ E` of an order-connected limit truncation that is followed
by a later time of the truncation. The subsequence and `E` are chosen before the flows. -/
theorem Setting.exists_subseq_tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts
    (hset : Setting P C J H) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ E : Set ℝ, volume E = 0 ∧
      ∀ (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ (P o).times),
        (∀ o, ∀ s ∈ (P o).times, ∀ t ∈ S o, s ≤ t → s ∈ S o) →
        ∀ (μ : ∀ o, ((P o).flow.restrict (hS o)).ConjugateHeatFlow) (J₀ : Set ℝ),
        C.ConjugateFlowConvergesWithinOnCompacts S hS μ J₀ → (S none).OrdConnected →
        ∀ t₀ ∈ I none \ E, ∀ (ht₀S : t₀ ∈ S none), (∃ s ∈ S none, t₀ < s) →
          ∀ (hA : t₀ ∈ A) (f : C.Space ⟨t₀, hA⟩ →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f →
            (∀ z, f z ∈ Icc (0 : ℝ) 1) →
            (∀ᶠ n in atTop, t₀ ∈ S (some (κ n)) ∧ t₀ ∈ C.commonTimes (some (κ n)) none) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t₀ ∈ S (some (κ n)))
              (hc : t₀ ∈ C.commonTimes (some (κ n)) none),
                |∫ y, f (C.embedding (some (κ n)) ⟨t₀, hc.1⟩ y)
                    ∂((μ (some (κ n))).probability ⟨t₀, hn⟩).toMeasure -
                  ∫ y, f (C.embedding none ⟨t₀, hc.2⟩ y)
                    ∂((μ none).probability ⟨t₀, ht₀S⟩).toMeasure| ≤ ε := by
  obtain ⟨κ, hκ, E, hE, hset'⟩ := hset.exists_subsequence
  refine ⟨κ, hκ, E, hE, fun S hS hdown μ J₀ hμ hSc t₀ ht₀ ht₀S hlater hA f L hfL hf01 => ?_⟩
  have hμ' : (C.reindex (Option.map κ)).ConjugateFlowConvergesWithinOnCompacts
      (fun o => S (o.map κ)) (fun o => hS (o.map κ)) (fun o => μ (o.map κ)) J₀ :=
    fun a b hab => (hμ a b hab).comp_strictMono hκ
  exact (hset' t₀ ht₀).tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts
    (fun o => hS (o.map κ)) (fun o => hdown (o.map κ)) hμ' hSc
    (mem_union_right _ (mem_singleton t₀)) ht₀S hlater hA f hfL hf01

/-- **Journal Claim 9.23.1 for conjugate heat kernels, in the paper's form with the null set
`E_∞`**: in the setting of Section 9.4, after passing to one subsequence `κ` there is a null set
`E` such that, for all points `x_i → x_∞` within the correspondence (journal Definition 6.10,
uniformly over any set `J₀`), at every `t₀ ∈ I^∞ \ E` with `t₀ < t(x_∞)`, eventually
`t₀ < t(x_{κ(i)})` and `t₀` is embedded, and the embedded conjugate heat kernels
`ν^{κ(i)}_{x_{κ(i)}; t₀}` converge to the embedded `ν^∞_{x_∞; t₀}` in the primal `W₁` distance of
the ambient slice. The subsequence and `E` are chosen before the points. -/
theorem Setting.exists_subseq_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin
    (hset : Setting P C J H) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ E : Set ℝ, volume E = 0 ∧
      ∀ (T : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (T o)) (J₀ : Set ℝ),
        C.PointConvergesWithin T x J₀ → ∀ t₀ ∈ I none \ E, ∀ (ht₀T : t₀ < T none),
          (∀ᶠ n in atTop, t₀ < T (some (κ n)) ∧ t₀ ∈ C.commonTimes (some (κ n)) none) ∧
          ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hc : t₀ ∈ C.commonTimes (some (κ n)) none)
            (hn : t₀ < T (some (κ n))),
            wassersteinOnePrimal
              (((P (some (κ n))).flow.kernelProbability ⟨t₀, C.subset_domain _ hc.1⟩
                (T (some (κ n))) hn.le (x (some (κ n)))).map
                  (C.embedding (some (κ n)) ⟨t₀, hc.1⟩))
              (((P none).flow.kernelProbability ⟨t₀, C.subset_domain _ hc.2⟩ (T none) ht₀T.le
                (x none)).map (C.embedding none ⟨t₀, hc.2⟩)) ≤ ε := by
  obtain ⟨κ, hκ, E, hE, hset'⟩ := hset.exists_subsequence
  refine ⟨κ, hκ, E, hE, fun T x J₀ hx t₀ ht₀ ht₀T => ?_⟩
  exact (hset' t₀ ht₀).eventually_wassersteinOnePrimal_kernel_le_of_pointConvergesWithin
    (hx.comp_strictMono hκ) (mem_union_right _ (mem_singleton t₀)) ht₀.1 ht₀T

end Bamler.MetricFlow.SmoothConvergence
