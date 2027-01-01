/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.CorrespondenceSliceBounds
/-! # Convergence of conjugate heat flows within a correspondence
Journal Definition 6.7 and Lemma 6.9. Conjugate heat flows live on arbitrary
truncations of the flow domains; one sequence of Lebesgue measurable exceptional
sets of vanishing volume controls the truncated domains, the embedded times and
the uniform ambient transport of the embedded probabilities.
-/
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure Filter
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}

/-- Journal Definition 6.7: conjugate heat flows on truncated domains `S o` converge within
the correspondence, uniformly over `J`. `J` lies in the limit truncation and eventually in the
source truncations; there are Lebesgue measurable exceptional sets `E n` in the ambient time
set such that, eventually, `J` avoids them, the source and limit truncations agree on the
ambient times outside them, and these times are embedded for both flows; their volumes tend to
zero; and the ambient transport of the embedded probabilities is uniformly small outside them. -/
def ConjugateFlowConvergesWithin (C : Correspondence.{u, v} F A) (S : Option ℕ → Set ℝ)
    (hS : ∀ o, S o ⊆ I o) (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow)
    (J : Set ℝ) : Prop :=
  J ⊆ S none ∧ (∀ᶠ n in atTop, J ⊆ S (some n)) ∧
    ∃ E : ℕ → Set ℝ, (∀ n, NullMeasurableSet (E n) volume ∧ E n ⊆ A) ∧
      (∀ᶠ n in atTop, J ∩ S none ⊆ (S (some n) ∩ A) \ E n ∧
        (S (some n) ∩ A) \ E n = (S none ∩ A) \ E n ∧
        (S none ∩ A) \ E n ⊆ C.commonTimes (some n) none) ∧
      Tendsto (fun n => volume (E n)) atTop (𝓝 0) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (t : ℝ) (hn : t ∈ S (some n)) (h₀ : t ∈ S none)
        (hc : t ∈ C.commonTimes (some n) none), t ∉ E n →
          wassersteinOnePrimal
            (((μ (some n)).probability ⟨t, hn⟩).map (C.embedding (some n) ⟨t, hc.1⟩))
            (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤ ε

/-- Journal Definition 6.7 on compact time-intervals: convergence within the correspondence
restricted to every compact interval of the limit truncation, uniformly over its part of `J`.
This literal form only tests intervals inside the actual truncation, which can leave only
singleton intervals when the limit time set has dense null holes; the hull form
`ConjugateFlowConvergesWithinOnCompactsIn` tests the intervals of an ambient hull instead. -/
def ConjugateFlowConvergesWithinOnCompacts (C : Correspondence.{u, v} F A)
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I o)
    (μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow) (J : Set ℝ) : Prop :=
  ∀ a b : ℝ, Icc a b ⊆ S none →
    ConjugateFlowConvergesWithin (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)) S hS μ
      (J ∩ Icc a b)

/-- The conjugate flows of the given full flows, restricted to their whole domains. -/
noncomputable def fullConjugate (ν : ∀ o, (F o).ConjugateHeatFlow) (o : Option ℕ) :
    ((F o).restrict (subset_rfl : I o ⊆ I o)).ConjugateHeatFlow :=
  (ν o).restrict (F o) subset_rfl

/-- Within-distances tending to zero give convergence of the conjugate flows on their whole
domains, uniformly over the retained set. Each exceptional set is the exceptional set of an
actual comparison at a radius tending to zero. -/
theorem conjugateFlowConvergesWithin_of_tendsto (C : Correspondence.{u, v} F A)
    (ν : ∀ o, (F o).ConjugateHeatFlow) {J : Set ℝ}
    (hlim : Tendsto (fun n => C.fDistanceWithin (some n) none (ν (some n)) (ν none) J)
      atTop (𝓝 0)) :
    ConjugateFlowConvergesWithin C I (fun _ => subset_rfl) (fullConjugate ν) J := by
  classical
  let d (n : ℕ) := C.fDistanceWithin (some n) none (ν (some n)) (ν none) J
  let ρ (n : ℕ) : ℝ := (d n).toReal + 1 / ((n : ℝ) + 1)
  have hρ (n : ℕ) : 0 < ρ n := by positivity
  have hex (n : ℕ) : ∃ E : Set ℝ, NullMeasurableSet E volume ∧ E ⊆ A ∧
      (d n < ⊤ → ∃ B : C.AdmissibleComparison (some n) none (ν (some n)) (ν none) J (ρ n),
        B.exceptional = E) := by
    by_cases hd : d n < ⊤
    · have hlt : d n < ENNReal.ofReal (ρ n) := by
        rw [← ENNReal.ofReal_toReal hd.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (hρ n)).mpr
          (lt_add_of_pos_right _ (by positivity))
      obtain ⟨r, ⟨B⟩, hr⟩ := fDistanceWithin_lt_iff.mp hlt
      let B' := B.monoRadius ((ENNReal.ofReal_lt_ofReal_iff (hρ n)).mp hr).le
      exact ⟨B'.exceptional, B'.measurable_exceptional, B'.exceptional_subset,
        fun _ => ⟨B', rfl⟩⟩
    · exact ⟨∅, nullMeasurableSet_empty, empty_subset _, fun h => absurd h hd⟩
  choose E hEm hEA hEB using hex
  have hfin : ∀ᶠ n in atTop, d n < ⊤ := hlim.eventually_lt_const ENNReal.zero_lt_top
  have hρlim : Tendsto ρ atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => (d n).toReal) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
      simpa only [Function.comp_def, ENNReal.toReal_zero] using this
    have h₂ := h₁.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using h₂
  have hJ : J ⊆ I none ∧ ∀ᶠ n in atTop, J ⊆ I (some n) := by
    have hB : ∀ᶠ n in atTop, J ⊆ C.commonTimes (some n) none := by
      filter_upwards [hfin] with n hn
      obtain ⟨B, -⟩ := hEB n hn
      exact B.subset_commonTimes
    obtain ⟨n, hn⟩ := hB.exists
    exact ⟨fun t ht => C.subset_domain none (hn ht).2,
      hB.mono fun n hn t ht => C.subset_domain (some n) (hn ht).1⟩
  refine ⟨hJ.1, hJ.2, E, fun n => ⟨hEm n, hEA n⟩, ?_, ?_, ?_⟩
  · filter_upwards [hfin] with n hn
    obtain ⟨B, hBE⟩ := hEB n hn
    have hgood : A \ E n ⊆ C.commonTimes (some n) none := fun t ht => B.defined (hBE ▸ ht)
    have hI (o : Option ℕ) (ho : o = some n ∨ o = none) : (I o ∩ A) \ E n = A \ E n := by
      ext t
      refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
      rcases ho with rfl | rfl
      · exact C.subset_domain _ (hgood h).1
      · exact C.subset_domain _ (hgood h).2
    refine ⟨?_, (hI _ (Or.inl rfl)).trans (hI _ (Or.inr rfl)).symm, ?_⟩
    · rw [hI _ (Or.inl rfl)]
      intro t ht
      exact hBE ▸ B.retained ht.1
    · rw [hI _ (Or.inr rfl)]
      exact hgood
  · have hvol : Tendsto (fun n => ENNReal.ofReal (ρ n ^ 2)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hρlim.pow 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvol
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hfin] with n hn
    obtain ⟨B, hBE⟩ := hEB n hn
    exact hBE ▸ B.volume_le
  · intro ε hε
    have hρε : ∀ᶠ n in atTop, ENNReal.ofReal (ρ n) ≤ ε := by
      have : Tendsto (fun n => ENNReal.ofReal (ρ n)) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal hρlim
      exact (this.eventually_lt_const hε).mono fun _ h => h.le
    filter_upwards [hfin, hρε] with n hn hnε t htn ht₀ hc htE
    obtain ⟨B, hBE⟩ := hEB n hn
    have hgood : t ∈ A \ B.exceptional :=
      ⟨C.subset_ambient none hc.2, by rw [hBE]; exact htE⟩
    exact (B.wassersteinOnePrimal_le ⟨t, hgood⟩).trans hnε

/-- Journal Remark 6.8, qualified: when each truncation lies before its terminal time `T o`
and contains the open past of it, convergence within the correspondence forces the terminal
times to converge, provided ambient limit times fill every left neighbourhood of `T none` with
positive volume and ambient source times fill every right neighbourhood of it with volume
eventually bounded below. Without such density the printed remark fails. -/
theorem ConjugateFlowConvergesWithin.tendsto_terminal {C : Correspondence.{u, v} F A}
    {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
    {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J : Set ℝ}
    (h : ConjugateFlowConvergesWithin C S hS μ J) {T : Option ℕ → ℝ}
    (hle : ∀ o, S o ⊆ Iic (T o)) (hpast : ∀ o, I o ∩ Iio (T o) ⊆ S o)
    (hleft : ∀ δ : ℝ, 0 < δ → 0 < volume (I none ∩ A ∩ Ioo (T none - δ) (T none)))
    (hright : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ n in atTop, c ≤ volume (I (some n) ∩ A ∩ Ioo (T none) (T none + δ))) :
    Tendsto (fun n => T (some n)) atTop (𝓝 (T none)) := by
  obtain ⟨-, -, E, hE, hgood, hvol, -⟩ := h
  have heq : ∀ᶠ n in atTop, (S (some n) ∩ A) \ E n = (S none ∩ A) \ E n :=
    hgood.mono fun _ h => h.2.1
  rw [tendsto_order]
  constructor
  · intro a ha
    have hpos := hleft (T none - a) (sub_pos.mpr ha)
    filter_upwards [heq, hvol.eventually_lt_const hpos] with n hn hsmall
    by_contra hna
    replace hna := not_lt.mp hna
    refine (hsmall.trans_le (measure_mono ?_)).false
    intro t ⟨⟨htI, htA⟩, hlo, hhi⟩
    by_contra htE
    have hmem : t ∈ (S none ∩ A) \ E n := ⟨⟨hpast none ⟨htI, hhi⟩, htA⟩, htE⟩
    rw [← hn] at hmem
    have := hle (some n) hmem.1.1
    simp only [mem_Iic] at this
    linarith
  · intro b hb
    obtain ⟨c, hc, hcn⟩ := hright (b - T none) (sub_pos.mpr hb)
    filter_upwards [heq, hvol.eventually_lt_const hc, hcn] with n hn hsmall hcn
    by_contra hnb
    replace hnb := not_lt.mp hnb
    refine (hsmall.trans_le (hcn.trans (measure_mono ?_))).false
    intro t ⟨⟨htI, htA⟩, hlo, hhi⟩
    by_contra htE
    have hmem : t ∈ (S (some n) ∩ A) \ E n :=
      ⟨⟨hpast (some n) ⟨htI, show t < T (some n) by linarith⟩, htA⟩, htE⟩
    rw [hn] at hmem
    have := hle none hmem.1.1
    simp only [mem_Iic] at this
    linarith

end Bamler.MetricFlow.Correspondence

namespace Bamler.MetricFlowPair
open MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}

/-- Journal Lemma 6.9 on the whole domain: convergence of metric flow pairs within a
correspondence implies convergence of their distinguished conjugate heat flows within the
same correspondence, uniformly over the same retained set. -/
theorem ConvergesWithin.conjugateFlowConvergesWithin {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithin P C J) :
    ConjugateFlowConvergesWithin C (fun o => (P o).times) (fun _ => subset_rfl)
      (fullConjugate fun o => (P o).conjugate) J :=
  conjugateFlowConvergesWithin_of_tendsto C (fun o => (P o).conjugate) h.2.2

/-- Journal Lemma 6.9 on compact time-intervals: convergence of metric flow pairs on compact
time-intervals implies convergence of their distinguished conjugate heat flows on compact
time-intervals within the same correspondence. -/
theorem ConvergesWithinOnCompacts.conjugateFlowConvergesWithinOnCompacts
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) :
    ConjugateFlowConvergesWithinOnCompacts C (fun o => (P o).times) (fun _ => subset_rfl)
      (fullConjugate fun o => (P o).conjugate) J := fun a b hab =>
  conjugateFlowConvergesWithin_of_tendsto _ (fun o => (P o).conjugate)
    (h a b (hab.trans (P none).subset)).2.2
end Bamler.MetricFlowPair
