/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithinWindows
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-! # Actual point convergence on an arbitrary common time window

Only the forward implication is needed: testing compact intervals inside the
smaller past discards no comparison data on those intervals. The original
kernel probabilities, ambient embeddings and exceptional sets are retained.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair

/-- Convergence of actual points passes to an arbitrary common time restriction
whenever all the chosen terminal points are admitted. No claim in the reverse
direction is made when earlier times have been removed. -/
theorem closedPointConvergesWithin_restrict_window
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A W J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (t : ∀ o, (P o).times) (admitted : ∀ o, (t o : ℝ) ∈ W)
    (x : ∀ o, (P o).flow.Slice (t o))
    (converges : C.PointConvergesWithin t x J) :
    let t' : ∀ o, (restrictFamily P W o).times :=
      fun o => ⟨t o, ⟨⟨(P o).subset (t o).property, admitted o⟩, (t o).property⟩⟩
    (restrictCorrespondence (P := P) C W).PointConvergesWithin t' x (J ∩ W) := by
  dsimp only
  refine ⟨converges.1, ?_⟩
  intro a b band
  have oldBand : Icc a b ⊆ (P none).times ∩ Iio (t none : ℝ) :=
    fun q hq => ⟨(band hq).1.2, (band hq).2⟩
  have window : Icc a b ⊆ W := fun q hq => (band hq).1.1.2
  have ambient : (A ∩ W) ∩ Icc a b = A ∩ Icc a b := by
    ext q
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,window h.2⟩,h.2⟩⟩
  have retained : (J ∩ W) ∩ Icc a b = J ∩ Icc a b := by
    ext q
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,window h.2⟩,h.2⟩⟩
  have pastBand (o : Option ℕ) :
      (restrictFamily P W o).times ∩ Iio (t o : ℝ) ∩ (A ∩ Icc a b) =
        (P o).times ∩ Iio (t o : ℝ) ∩ (A ∩ Icc a b) := by
    ext q
    exact ⟨fun h => ⟨⟨h.1.1.2,h.1.2⟩,h.2⟩,
      fun h => ⟨⟨⟨⟨(P o).subset h.1.1,window h.2.2⟩,h.1.1⟩,h.1.2⟩,h.2⟩⟩
  have retainedBand : (J ∩ Icc a b) ∩
      ((restrictFamily P W none).times ∩ Iio (t none : ℝ)) =
        (J ∩ Icc a b) ∩ ((P none).times ∩ Iio (t none : ℝ)) := by
    ext q
    exact ⟨fun h => ⟨h.1,⟨h.2.1.2,h.2.2⟩⟩,
      fun h => ⟨h.1,⟨⟨⟨(P none).subset h.2.1,window h.1.2⟩,h.2.1⟩,h.2.2⟩⟩⟩
  obtain ⟨hJ, hJn, E, hE, good, vanishes, cost⟩ := converges.2 a b oldBand
  have lift (o : Option ℕ) {q : ℝ} (hq : q ∈ C.times o) (hW : q ∈ W) :
      q ∈ (restrictCorrespondence (P := P) C W).times o :=
    ⟨⟨hq, ⟨⟨(P o).subset (C.subset_domain o hq), hW⟩, C.subset_domain o hq⟩⟩,
      C.subset_ambient o hq, hW⟩
  refine ⟨?_, ?_, E, ?_, ?_, vanishes, ?_⟩
  · intro q hq
    have hj := hJ (retained.le hq)
    exact ⟨⟨⟨(P none).subset hj.1, hq.1.2⟩, hj.1⟩, hj.2⟩
  · filter_upwards [hJn] with n hn
    intro q hq
    have hj := hn (retained.le hq)
    exact ⟨⟨⟨(P (some n)).subset hj.1, hq.1.2⟩, hj.1⟩, hj.2⟩
  · intro n
    simpa only [ambient] using hE n
  · filter_upwards [good] with n hn
    refine ⟨?_, ?_, ?_⟩
    · simpa only [retained,ambient,pastBand,retainedBand] using hn.1
    · simpa only [ambient,pastBand] using hn.2.1
    · intro q hq
      have old : q ∈ (((P none).times ∩ Iio (t none : ℝ)) ∩ (A ∩ Icc a b)) \ E n := by
        simpa only [ambient,pastBand] using hq
      have hc := hn.2.2 old
      have hW := window old.1.2.2
      exact ⟨⟨lift _ hc.1.1 hW,⟨⟨hc.1.2.1,hW⟩,hc.1.2.2⟩⟩,
        ⟨lift _ hc.2.1 hW,⟨⟨hc.2.2.1,hW⟩,hc.2.2.2⟩⟩⟩
  · intro ε hε
    filter_upwards [cost ε hε] with n hn
    intro q hqn hq0 hc hqE
    exact hn q ⟨hqn.1.2,hqn.2⟩ ⟨hq0.1.2,hq0.2⟩
      ⟨⟨hc.1.1.1.1,⟨hc.1.2.1.1,hc.1.2.2⟩⟩,
        ⟨hc.2.1.1.1,⟨hc.2.2.1.1,hc.2.2.2⟩⟩⟩ hqE

end RicciFlow.VolumeDichotomy
