/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentProductTimeSlice
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact

/-! A common genuine negative time for two native flow convergences.
This is a direct use of journal Lemma 6.3, with its actual null exceptional
sets, and does not require a product metric-flow constructor. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
universe u v w z
namespace RicciFlow.VolumeDichotomy

/-- Native convergence on compact intervals passes to every strict subsequence. -/
theorem tangent_convergesWithinOnCompacts_comp_strictMono
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    {P : ∀ o, Bamler.MetricFlowPair.{u} (I o)}
    {C : Bamler.MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : Bamler.MetricFlowPair.ConvergesWithinOnCompacts P C J)
    {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    Bamler.MetricFlowPair.ConvergesWithinOnCompacts
      (fun o => P (o.map κ)) (C.reindex (Option.map κ)) J := by
  intro a b hab
  refine ⟨(h a b hab).1, hκ.tendsto_atTop.eventually (h a b hab).2.1, ?_⟩
  have hl := (h a b hab).2.2.comp hκ.tendsto_atTop
  change Tendsto (fun n => (C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).fDistanceWithin
    (some (κ n)) none (P (some (κ n))).conjugate (P none).conjugate (J ∩ Icc a b)) atTop (𝓝 0) at hl
  change Tendsto (fun n =>
    ((C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)).reindex (Option.map κ)).fDistanceWithin
      (some n) none (P (some (κ n))).conjugate (P none).conjugate (J ∩ Icc a b)) atTop (𝓝 0)
  simpa only [Bamler.MetricFlow.Correspondence.fDistanceWithin_reindex, Option.map_some,
    Option.map_none, Function.comp_apply] using hl

/-- Given two genuine native limits, one strict subsequence converges retaining
the same time in any prescribed negative open interval in both limit domains.
The correspondences and flow pairs remain the original ones, reindexed. -/
theorem exists_common_negative_retained_time
    {I K : Option ℕ → Set ℝ} {A B : Set ℝ}
    (P : ∀ o, Bamler.MetricFlowPair.{u} (I o))
    (Q : ∀ o, Bamler.MetricFlowPair.{w} (K o))
    (C : Bamler.MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (D : Bamler.MetricFlow.Correspondence.{w, z} (fun o => (Q o).flow) B)
    (hI : (I none).OrdConnected) (hK : (K none).OrdConnected)
    (hP : Bamler.MetricFlowPair.ConvergesWithinOnCompacts P C ∅)
    (hQ : Bamler.MetricFlowPair.ConvergesWithinOnCompacts Q D ∅)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0)
    (hwin : Ioo a b ⊆ I none ∩ K none) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ t : ℝ, t ∈ Ioo a b ∧ t < 0 ∧
      Bamler.MetricFlowPair.ConvergesWithinOnCompacts
        (fun o => P (o.map κ)) (C.reindex (Option.map κ)) {t} ∧
      Bamler.MetricFlowPair.ConvergesWithinOnCompacts
        (fun o => Q (o.map κ)) (D.reindex (Option.map κ)) {t} := by
  obtain ⟨κ, hκ, E, -, -, -, hE, -, -, hPt⟩ :=
    Bamler.MetricFlowPair.ConvergesWithinOnCompacts.exists_subsequence_timewise hI hP
  have hQκ := tangent_convergesWithinOnCompacts_comp_strictMono hQ hκ
  obtain ⟨σ, hσ, F, -, -, -, hF, -, -, hQt⟩ :=
    Bamler.MetricFlowPair.ConvergesWithinOnCompacts.exists_subsequence_timewise
      (I := fun o => K (o.map κ)) (P := fun o => Q (o.map κ))
      (C := D.reindex (Option.map κ)) hK hQκ
  have hnull : volume ((⋂ n, E n) ∪ (⋂ n, F n)) = 0 := measure_union_null hE hF
  have hn : (Ioo a b \ ((⋂ n, E n) ∪ (⋂ n, F n))).Nonempty := by
    apply nonempty_of_measure_ne_zero
    rw [measure_sdiff_null hnull]
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨t, ht, htbad⟩ := hn
  have hp := hPt t ⟨(hwin ht).1, fun he => htbad (Or.inl he)⟩
  have hq := hQt t ⟨(hwin ht).2, fun he => htbad (Or.inr he)⟩
  have hopt : (Option.map κ ∘ Option.map σ) = Option.map (κ ∘ σ) := by
    funext o
    cases o <;> rfl
  refine ⟨κ ∘ σ, hκ.comp hσ, t, ht, lt_of_lt_of_le ht.2 hb, ?_, ?_⟩
  · have hh := tangent_convergesWithinOnCompacts_comp_strictMono hp hσ
    change Bamler.MetricFlowPair.ConvergesWithinOnCompacts
      (fun o => P ((Option.map κ ∘ Option.map σ) o))
      (C.reindex (Option.map κ ∘ Option.map σ)) (∅ ∪ {t}) at hh
    rw [hopt] at hh
    simpa only [empty_union] using hh
  · change Bamler.MetricFlowPair.ConvergesWithinOnCompacts
      (fun o => Q ((Option.map κ ∘ Option.map σ) o))
      (D.reindex (Option.map κ ∘ Option.map σ)) (∅ ∪ {t}) at hq
    rw [hopt] at hq
    simpa only [empty_union] using hq

/-- A retained time in the limiting ambient domain is an actual time of the
limiting pair, even if its original domain was only conull. -/
theorem tangent_mem_limit_times_of_retained
    {I : Option ℕ → Set ℝ} {A J : Set ℝ}
    {P : ∀ o, Bamler.MetricFlowPair.{u} (I o)}
    {C : Bamler.MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : Bamler.MetricFlowPair.ConvergesWithinOnCompacts P C J)
    {t : ℝ} (ht : t ∈ I none) (htJ : t ∈ J) : t ∈ (P none).times := by
  obtain ⟨n, hn⟩ := ((h t t (by simpa only [Icc_self, singleton_subset_iff] using ht)).2.1).exists
  exact C.subset_domain none (hn.2 ⟨htJ, by simp⟩).2

/-- Two actual native limits have genuine slice-probability GW convergence at
one common negative time along one strict subsequence. All selected source
slices exist, including the first selected index. -/
theorem exists_common_negative_slice_convergence
    {I K : Option ℕ → Set ℝ} {A B : Set ℝ}
    (P : ∀ o, Bamler.MetricFlowPair.{u} (I o))
    (Q : ∀ o, Bamler.MetricFlowPair.{w} (K o))
    (C : Bamler.MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (D : Bamler.MetricFlow.Correspondence.{w, z} (fun o => (Q o).flow) B)
    (hI : (I none).OrdConnected) (hK : (K none).OrdConnected)
    (hP : Bamler.MetricFlowPair.ConvergesWithinOnCompacts P C ∅)
    (hQ : Bamler.MetricFlowPair.ConvergesWithinOnCompacts Q D ∅)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0)
    (hwin : Ioo a b ⊆ I none ∩ K none) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ t : ℝ, t ∈ Ioo a b ∧ t < 0 ∧
      ∃ hp : t ∈ (P none).times, ∃ hq : t ∈ (Q none).times,
      ∃ hpn : ∀ n, t ∈ (P (some (κ n))).times,
      ∃ hqn : ∀ n, t ∈ (Q (some (κ n))).times,
        Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne
          ((P (some (κ n))).conjugate.probability ⟨t, hpn n⟩)
          ((P none).conjugate.probability ⟨t, hp⟩)) atTop (𝓝 0) ∧
        Tendsto (fun n => ProbabilityMeasure.gromovWassersteinOne
          ((Q (some (κ n))).conjugate.probability ⟨t, hqn n⟩)
          ((Q none).conjugate.probability ⟨t, hq⟩)) atTop (𝓝 0) := by
  obtain ⟨κ, hκ, t, ht, ht0, hp, hq⟩ :=
    exists_common_negative_retained_time P Q C D hI hK hP hQ hab hb hwin
  have hpt := tangent_mem_limit_times_of_retained hp (hwin ht).1 (by simp)
  have hqt := tangent_mem_limit_times_of_retained hq (hwin ht).2 (by simp)
  obtain ⟨Np, hpn, hpl⟩ := exists_tangentSlice_convergence_of_convergesWithinOnCompacts
    (fun o => P (o.map κ)) (C.reindex (Option.map κ)) hp ⟨t, hpt⟩ (by simp)
  obtain ⟨Nq, hqn, hql⟩ := exists_tangentSlice_convergence_of_convergesWithinOnCompacts
    (fun o => Q (o.map κ)) (D.reindex (Option.map κ)) hq ⟨t, hqt⟩ (by simp)
  have hp' (n : ℕ) : t ∈ (P (some (κ (n + (Np + Nq))))).times := by
    have hh := hpn (n + Nq)
    change t ∈ (P (some (κ ((n + Nq) + Np)))).times at hh
    rwa [show (n + Nq) + Np = n + (Np + Nq) by omega] at hh
  have hq' (n : ℕ) : t ∈ (Q (some (κ (n + (Np + Nq))))).times := by
    have hh := hqn (n + Np)
    change t ∈ (Q (some (κ ((n + Np) + Nq)))).times at hh
    rwa [show (n + Np) + Nq = n + (Np + Nq) by omega] at hh
  refine ⟨fun n => κ (n + (Np + Nq)), (fun _ _ hab => hκ (Nat.add_lt_add_right hab _)),
    t, ht, ht0, hpt, hqt, hp', hq', ?_, ?_⟩
  · refine Filter.Tendsto.congr' (Eventually.of_forall fun n => ?_)
      (hpl.comp (tendsto_add_atTop_nat Nq))
    change ProbabilityMeasure.gromovWassersteinOne
      ((P (some (κ ((n + Nq) + Np)))).conjugate.probability ⟨t, _⟩)
      ((P none).conjugate.probability ⟨t, hpt⟩) = _
    have hcost (i j : ℕ) (hij : i = j)
        (hi : t ∈ (P (some (κ i))).times) (hj : t ∈ (P (some (κ j))).times) :
        ProbabilityMeasure.gromovWassersteinOne
          ((P (some (κ i))).conjugate.probability ⟨t, hi⟩)
          ((P none).conjugate.probability ⟨t, hpt⟩) =
        ProbabilityMeasure.gromovWassersteinOne
          ((P (some (κ j))).conjugate.probability ⟨t, hj⟩)
          ((P none).conjugate.probability ⟨t, hpt⟩) := by
      subst j
      rfl
    exact hcost _ _ (by omega) _ _
  · refine Filter.Tendsto.congr' (Eventually.of_forall fun n => ?_)
      (hql.comp (tendsto_add_atTop_nat Np))
    change ProbabilityMeasure.gromovWassersteinOne
      ((Q (some (κ ((n + Np) + Nq)))).conjugate.probability ⟨t, _⟩)
      ((Q none).conjugate.probability ⟨t, hqt⟩) = _
    have hcost (i j : ℕ) (hij : i = j)
        (hi : t ∈ (Q (some (κ i))).times) (hj : t ∈ (Q (some (κ j))).times) :
        ProbabilityMeasure.gromovWassersteinOne
          ((Q (some (κ i))).conjugate.probability ⟨t, hi⟩)
          ((Q none).conjugate.probability ⟨t, hqt⟩) =
        ProbabilityMeasure.gromovWassersteinOne
          ((Q (some (κ j))).conjugate.probability ⟨t, hj⟩)
          ((Q none).conjugate.probability ⟨t, hqt⟩) := by
      subst j
      rfl
    exact hcost _ _ (by omega) _ _

end RicciFlow.VolumeDichotomy
