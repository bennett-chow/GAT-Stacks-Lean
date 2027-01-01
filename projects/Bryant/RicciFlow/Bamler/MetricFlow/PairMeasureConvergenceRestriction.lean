/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceRestriction
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
/-! # Probability and point convergence on the actual strict-past pair restrictions
All terminal times lie strictly below the common cutoff. Their open pasts are
unchanged, and each tested compact window retains the original exceptional sets,
embeddings and generated kernel measures in both directions.
-/
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlowPair
/-- Actual measure convergence is preserved and reflected by the canonical pair
restriction strictly above every terminal time, with the retained set intersected
with the new time domain. The generated kernel mixtures are unchanged. -/
theorem restrictCorrespondence_measureConvergesWithin_iff_of_lt
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (T : ℝ) (t : ∀ o, (P o).times) (ht : ∀ o, (t o : ℝ) < T)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice (t o))) (J : Set ℝ) :
    let t' : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ Iio T ⊆ I o)).times :=
      fun o => ⟨t o, ⟨⟨(P o).subset (t o).2, ht o⟩, (t o).2⟩⟩
    (restrictIndexedCorrespondence P C (Iio T)).MeasureConvergesWithin t' μ (J ∩ Iio T) ↔
      C.MeasureConvergesWithin t μ J := by
  dsimp only
  unfold MetricFlow.Correspondence.MeasureConvergesWithin
  have hpast (o : Option ℕ) :
      ((P o).restrict (inter_subset_left : I o ∩ Iio T ⊆ I o)).times ∩ Iio (t o : ℝ) =
        (P o).times ∩ Iio (t o : ℝ) := by
    ext s
    constructor
    · exact fun hs => ⟨hs.1.2, hs.2⟩
    · exact fun hs => ⟨⟨⟨(P o).subset hs.1, hs.2.trans (ht o)⟩, hs.1⟩, hs.2⟩
  have hamb (a b : ℝ) (hab : Icc a b ⊆ (P none).times ∩ Iio (t none : ℝ)) :
      (A ∩ Iio T) ∩ Icc a b = A ∩ Icc a b := by
    ext s
    exact ⟨fun hs => ⟨hs.1.1, hs.2⟩,
      fun hs => ⟨⟨hs.1, (hab hs.2).2.trans (ht none)⟩, hs.2⟩⟩
  have hret (a b : ℝ) (hab : Icc a b ⊆ (P none).times ∩ Iio (t none : ℝ)) :
      (J ∩ Iio T) ∩ Icc a b = J ∩ Icc a b := by
    ext s
    exact ⟨fun hs => ⟨hs.1.1, hs.2⟩,
      fun hs => ⟨⟨hs.1, (hab hs.2).2.trans (ht none)⟩, hs.2⟩⟩
  have liftTime (o : Option ℕ) {s : ℝ} (hs : s ∈ C.times o) (hcut : s < T) :
      s ∈ (restrictIndexedCorrespondence P C (Iio T)).times o :=
    ⟨⟨hs, ⟨⟨(P o).subset (C.subset_domain o hs), hcut⟩, C.subset_domain o hs⟩⟩,
      C.subset_ambient o hs, hcut⟩
  apply and_congr_right
  intro _
  constructor
  · intro h a b hab
    have hab' : Icc a b ⊆
        ((P none).restrict (inter_subset_left : I none ∩ Iio T ⊆ I none)).times ∩
          Iio (t none : ℝ) := by simpa only [hpast] using hab
    obtain ⟨hJ, hnJ, E, hE, hgood, hvol, hw⟩ := h a b hab'
    refine ⟨?_, ?_, E, ?_, ?_, hvol, ?_⟩
    · simpa only [hpast, hret a b hab] using hJ
    · exact hnJ.mono fun n hn => by simpa only [hpast, hret a b hab] using hn
    · intro n
      simpa only [hamb a b hab] using hE n
    · filter_upwards [hgood] with n hn
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hpast, hamb a b hab, hret a b hab] using hn.1
      · simpa only [hpast, hamb a b hab] using hn.2.1
      · intro s hs
        have hc := hn.2.2 (by simpa only [hpast, hamb a b hab] using hs)
        exact ⟨⟨hc.1.1.1.1, ⟨hc.1.2.1.1, hc.1.2.2⟩⟩,
          ⟨hc.2.1.1.1, ⟨hc.2.2.1.1, hc.2.2.2⟩⟩⟩
    · intro ε hε
      filter_upwards [hw ε hε] with n hn
      intro s hsn hs0 hc hsE
      have hcut : s < T := hs0.2.trans (ht none)
      have hsn' : s ∈ ((P (some n)).restrict
          (inter_subset_left : I (some n) ∩ Iio T ⊆ I (some n))).times ∩
            Iio (t (some n) : ℝ) := by simpa only [hpast] using hsn
      have hs0' : s ∈ ((P none).restrict
          (inter_subset_left : I none ∩ Iio T ⊆ I none)).times ∩ Iio (t none : ℝ) := by
        simpa only [hpast] using hs0
      exact hn s hsn' hs0'
        ⟨⟨liftTime _ hc.1.1 hcut, ⟨⟨hc.1.2.1, hcut⟩, hc.1.2.2⟩⟩,
          ⟨liftTime _ hc.2.1 hcut, ⟨⟨hc.2.2.1, hcut⟩, hc.2.2.2⟩⟩⟩ hsE
  · intro h a b hab'
    have hab : Icc a b ⊆ (P none).times ∩ Iio (t none : ℝ) := by
      simpa only [hpast] using hab'
    obtain ⟨hJ, hnJ, E, hE, hgood, hvol, hw⟩ := h a b hab
    refine ⟨?_, ?_, E, ?_, ?_, hvol, ?_⟩
    · simpa only [hpast, hret a b hab] using hJ
    · exact hnJ.mono fun n hn => by simpa only [hpast, hret a b hab] using hn
    · intro n
      simpa only [hamb a b hab] using hE n
    · filter_upwards [hgood] with n hn
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hpast, hamb a b hab, hret a b hab] using hn.1
      · simpa only [hpast, hamb a b hab] using hn.2.1
      · intro s hs
        have hs' : (s ∈ ((P none).times ∩ Iio (t none : ℝ)) ∩ (A ∩ Icc a b)) ∧ s ∉ E n := by
          simpa only [hpast, hamb a b hab, Set.mem_sdiff] using hs
        have hc := hn.2.2 hs'
        have hcut : s < T := hs'.1.1.2.trans (ht none)
        exact ⟨⟨liftTime _ hc.1.1 hcut, ⟨⟨hc.1.2.1, hcut⟩, hc.1.2.2⟩⟩,
          ⟨liftTime _ hc.2.1 hcut, ⟨⟨hc.2.2.1, hcut⟩, hc.2.2.2⟩⟩⟩
    · intro ε hε
      filter_upwards [hw ε hε] with n hn
      intro s hsn hs0 hc hsE
      have hsn' : s ∈ (P (some n)).times ∩ Iio (t (some n) : ℝ) := by
        simpa only [hpast] using hsn
      have hs0' : s ∈ (P none).times ∩ Iio (t none : ℝ) := by
        simpa only [hpast] using hs0
      exact hn s hsn' hs0'
        ⟨⟨hc.1.1.1.1, ⟨hc.1.2.1.1, hc.1.2.2⟩⟩,
          ⟨hc.2.1.1.1, ⟨hc.2.2.1.1, hc.2.2.2⟩⟩⟩ hsE

/-- Actual point convergence is preserved and reflected below the common cutoff.
Points at the excluded cutoff are not asserted to belong to the restricted flow. -/
theorem restrictCorrespondence_pointConvergesWithin_iff_of_lt
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (T : ℝ) (t : ∀ o, (P o).times) (ht : ∀ o, (t o : ℝ) < T)
    (x : ∀ o, (P o).flow.Slice (t o)) (J : Set ℝ) :
    let t' : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ Iio T ⊆ I o)).times :=
      fun o => ⟨t o, ⟨⟨(P o).subset (t o).2, ht o⟩, (t o).2⟩⟩
    (restrictIndexedCorrespondence P C (Iio T)).PointConvergesWithin t' x (J ∩ Iio T) ↔
      C.PointConvergesWithin t x J :=
  restrictCorrespondence_measureConvergesWithin_iff_of_lt P C T t ht
    (fun o => (Measure.dirac (x o)).toProbabilityMeasure) J

end Bamler.MetricFlowPair
