/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairMeasureConvergenceRestriction

/-! # Point convergence passes to the actual pairs restricted to a window

`restrictCorrespondence_measureConvergesWithin_iff_of_lt` treats the strict past
`Iio T`. For an arbitrary common window `W` containing all the terminal times,
the restricted open pasts are the original open pasts intersected with `W`, so
every compact interval tested by the restricted convergence is a compact interval
tested by the original convergence, with the same exceptional sets, embeddings and
generated kernel measures. Hence measure (and point) convergence in the original
correspondence implies it in the restricted correspondence, with retained set
`J ∩ W`. (The converse would also need the original intervals reaching below `W`,
and is not asserted.)
-/

open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal Topology
universe u v
noncomputable section
namespace Bamler.MetricFlowPair

/-- Actual measure convergence passes to the canonical pair restriction to any common
window containing every terminal time, with the retained set intersected with the
window. -/
theorem restrictCorrespondence_measureConvergesWithin_of_mem
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (W : Set ℝ) (t : ∀ o, (P o).times) (ht : ∀ o, (t o : ℝ) ∈ W)
    (μ : ∀ o, ProbabilityMeasure ((P o).flow.Slice (t o))) (J : Set ℝ) :
    let t' : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times :=
      fun o => ⟨t o, ⟨⟨(P o).subset (t o).2, ht o⟩, (t o).2⟩⟩
    C.MeasureConvergesWithin t μ J →
      (restrictIndexedCorrespondence P C W).MeasureConvergesWithin t' μ (J ∩ W) := by
  dsimp only
  unfold MetricFlow.Correspondence.MeasureConvergesWithin
  rintro ⟨hlim, h⟩
  refine ⟨hlim, ?_⟩
  intro a b hab'
  have hW : Icc a b ⊆ W := fun s hs => (hab' hs).1.1.2
  have hab : Icc a b ⊆ (P none).times ∩ Iio (t none : ℝ) :=
    fun s hs => ⟨(hab' hs).1.2, (hab' hs).2⟩
  have hpast (o : Option ℕ) (s : ℝ) (hs : s ∈ Icc a b) :
      s ∈ ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times ∩ Iio (t o : ℝ) ↔
        s ∈ (P o).times ∩ Iio (t o : ℝ) :=
    ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨⟨(P o).subset h.1, hW hs⟩, h.1⟩, h.2⟩⟩
  have hamb : (A ∩ W) ∩ Icc a b = A ∩ Icc a b := by
    ext s
    exact ⟨fun hs => ⟨hs.1.1, hs.2⟩, fun hs => ⟨⟨hs.1, hW hs.2⟩, hs.2⟩⟩
  have liftTime (o : Option ℕ) {s : ℝ} (hs : s ∈ C.times o) (hsW : s ∈ W) :
      s ∈ (restrictIndexedCorrespondence P C W).times o :=
    ⟨⟨hs, ⟨⟨(P o).subset (C.subset_domain o hs), hsW⟩, C.subset_domain o hs⟩⟩,
      C.subset_ambient o hs, hsW⟩
  obtain ⟨hJ, hnJ, E, hE, hgood, hvol, hw⟩ := h a b hab
  refine ⟨?_, ?_, E, ?_, ?_, hvol, ?_⟩
  · exact fun s hs => hab' hs.2
  · filter_upwards [hnJ] with n hn
    intro s hs
    exact (hpast (some n) s hs.2).mpr (hn ⟨hs.1.1, hs.2⟩)
  · intro n
    rw [hamb]
    exact hE n
  · filter_upwards [hgood] with n hn
    have hset (o : Option ℕ) :
        (((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times ∩ Iio (t o : ℝ) ∩
            ((A ∩ W) ∩ Icc a b)) \ E n =
          ((P o).times ∩ Iio (t o : ℝ) ∩ (A ∩ Icc a b)) \ E n := by
      ext s
      constructor
      · rintro ⟨⟨hs1, hs2⟩, hs3⟩
        exact ⟨⟨(hpast o s hs2.2).mp hs1, hs2.1.1, hs2.2⟩, hs3⟩
      · rintro ⟨⟨hs1, hs2⟩, hs3⟩
        exact ⟨⟨(hpast o s hs2.2).mpr hs1, ⟨hs2.1, hW hs2.2⟩, hs2.2⟩, hs3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      have hs0 : s ∈ (J ∩ Icc a b) ∩ ((P none).times ∩ Iio (t none : ℝ)) :=
        ⟨⟨hs.1.1.1, hs.1.2⟩, (hpast none s hs.1.2).mp hs.2⟩
      rw [hset (some n)]
      exact hn.1 hs0
    · rw [hset (some n), hset none]
      exact hn.2.1
    · intro s hs
      rw [hset none] at hs
      have hc := hn.2.2 hs
      have hsW : s ∈ W := hW hs.1.2.2
      exact ⟨⟨liftTime _ hc.1.1 hsW, ⟨⟨hc.1.2.1, hsW⟩, hc.1.2.2⟩⟩,
        ⟨liftTime _ hc.2.1 hsW, ⟨⟨hc.2.2.1, hsW⟩, hc.2.2.2⟩⟩⟩
  · intro ε hε
    filter_upwards [hw ε hε] with n hn
    intro s hsn hs0 hc hsE
    have hsn' : s ∈ (P (some n)).times ∩ Iio (t (some n) : ℝ) := ⟨hsn.1.2, hsn.2⟩
    have hs0' : s ∈ (P none).times ∩ Iio (t none : ℝ) := ⟨hs0.1.2, hs0.2⟩
    exact hn s hsn' hs0'
      ⟨⟨hc.1.1.1.1, ⟨hc.1.2.1.1, hc.1.2.2⟩⟩,
        ⟨hc.2.1.1.1, ⟨hc.2.2.1.1, hc.2.2.2⟩⟩⟩ hsE

/-- Actual point convergence passes to the canonical pair restriction to any common
window containing every terminal time, with the retained set intersected with the
window. -/
theorem restrictCorrespondence_pointConvergesWithin_of_mem
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (W : Set ℝ) (t : ∀ o, (P o).times) (ht : ∀ o, (t o : ℝ) ∈ W)
    (x : ∀ o, (P o).flow.Slice (t o)) (J : Set ℝ) :
    let t' : ∀ o, ((P o).restrict (inter_subset_left : I o ∩ W ⊆ I o)).times :=
      fun o => ⟨t o, ⟨⟨(P o).subset (t o).2, ht o⟩, (t o).2⟩⟩
    C.PointConvergesWithin t x J →
      (restrictIndexedCorrespondence P C W).PointConvergesWithin t' x (J ∩ W) :=
  restrictCorrespondence_measureConvergesWithin_of_mem P C W t ht
    (fun o => (Measure.dirac (x o)).toProbabilityMeasure) J

end Bamler.MetricFlowPair
