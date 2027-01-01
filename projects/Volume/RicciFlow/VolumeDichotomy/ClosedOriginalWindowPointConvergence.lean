/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPairWindow
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr

/-! # Forward point convergence on the original restricted comparison

Only restriction is asserted. Every compact interval tested in the smaller
past already belongs to the original past, with identical kernel measures.
-/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Restrict actual point convergence when each terminal point is admitted
by the window. No reflection or lower-endpoint assertion is required. -/
theorem original_pointConvergesWithin_restrict_of_admitted
    {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A W : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (t : ∀ o, (P o).times) (ht : ∀ o, (t o : ℝ) ∈ W)
    (x : ∀ o, (P o).flow.Slice (t o))
    (hx : C.PointConvergesWithin t x ∅) :
    let t' : ∀ o, (restrictFamily P W o).times :=
      fun o => ⟨t o, ⟨⟨(P o).subset (t o).2, ht o⟩, (t o).2⟩⟩
    (restrictCorrespondence (P := P) C W).PointConvergesWithin t' x ∅ := by
  intro t'
  unfold Correspondence.PointConvergesWithin Correspondence.MeasureConvergesWithin at hx ⊢
  refine ⟨hx.1, ?_⟩
  intro a b hab
  have habW : Icc a b ⊆ W := fun s hs => (hab hs).1.1.2
  have hab' : Icc a b ⊆ (P none).times ∩ Iio (t none : ℝ) :=
    fun s hs => ⟨(hab hs).1.2, (hab hs).2⟩
  have hamb : (A ∩ W) ∩ Icc a b = A ∩ Icc a b := by
    ext s
    exact ⟨fun hs => ⟨hs.1.1, hs.2⟩, fun hs => ⟨⟨hs.1, habW hs.2⟩, hs.2⟩⟩
  have hpast (o : Option ℕ) :
      ((restrictFamily P W o).times ∩ Iio (t' o : ℝ)) ∩ ((A ∩ W) ∩ Icc a b) =
        ((P o).times ∩ Iio (t o : ℝ)) ∩ (A ∩ Icc a b) := by
    ext s
    constructor
    · exact fun hs => ⟨⟨hs.1.1.2, hs.1.2⟩, ⟨hs.2.1.1, hs.2.2⟩⟩
    · exact fun hs => ⟨⟨⟨⟨(P o).subset hs.1.1, habW hs.2.2⟩, hs.1.1⟩, hs.1.2⟩,
        ⟨⟨hs.2.1, habW hs.2.2⟩, hs.2.2⟩⟩
  have liftTime (o : Option ℕ) {s : ℝ} (hs : s ∈ C.times o) (hw : s ∈ W) :
      s ∈ (restrictCorrespondence (P := P) C W).times o :=
    ⟨⟨hs, ⟨⟨(P o).subset (C.subset_domain o hs), hw⟩, C.subset_domain o hs⟩⟩,
      C.subset_ambient o hs, hw⟩
  obtain ⟨hJ, hnJ, E, hE, hgood, hvol, hw⟩ := hx.2 a b hab'
  unfold Correspondence.ConjugateFlowConvergesWithin
  simp only [Set.empty_inter]
  refine ⟨empty_subset _, Eventually.of_forall fun _ => empty_subset _, E, ?_, ?_, hvol, ?_⟩
  · intro k
    simpa only [hamb] using hE k
  · filter_upwards [hgood] with k hk
    refine ⟨empty_subset _, ?_, ?_⟩
    · simpa only [hpast] using hk.2.1
    · intro s hs
      have hs' : s ∈ (((P none).times ∩ Iio (t none : ℝ)) ∩ (A ∩ Icc a b)) \ E k := by
        simpa only [hpast] using hs
      have hc := hk.2.2 hs'
      have hcut : s ∈ W := habW hs'.1.2.2
      exact ⟨⟨liftTime _ hc.1.1 hcut,
        ⟨⟨hc.1.2.1, hcut⟩, hc.1.2.2⟩⟩,
        ⟨liftTime _ hc.2.1 hcut, ⟨⟨hc.2.2.1, hcut⟩, hc.2.2.2⟩⟩⟩
  · intro ε hε
    filter_upwards [hw ε hε] with k hk
    intro s hsk hs0 hc hsE
    exact hk s ⟨hsk.1.2, hsk.2⟩ ⟨hs0.1.2, hs0.2⟩
      ⟨⟨hc.1.1.1.1, ⟨hc.1.2.1.1, hc.1.2.2⟩⟩,
        ⟨hc.2.1.1.1, ⟨hc.2.2.1.1, hc.2.2.2⟩⟩⟩ hsE

/-- An open target window admits the same original representatives eventually.
Changing only the absent finite prefix retains actual point convergence. -/
theorem exists_original_window_admitted_family
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A W : Set ℝ}
    (C : Correspondence.{u, v} F A) (hWo : IsOpen W)
    (X : ∀ o, (F o).SpaceTime)
    (hX : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) ∅)
    (h0 : ((X none).time : ℝ) ∈ W)
    (hne : ∀ o, ∃ z : (F o).SpaceTime, (z.time : ℝ) ∈ W) :
    ∃ Z : ∀ o, (F o).SpaceTime, Z none = X none ∧
      (∀ᶠ k in atTop, Z (some k) = X (some k)) ∧
      (∀ o, ((Z o).time : ℝ) ∈ W) ∧
      C.PointConvergesWithin (fun o => (Z o).time) (fun o => (Z o).point) ∅ := by
  classical
  let Z (o : Option ℕ) : (F o).SpaceTime :=
    if _hw : ((X o).time : ℝ) ∈ W then X o else (hne o).choose
  have hz0 : Z none = X none := dite_eq_left h0
  have he : ∀ᶠ k in atTop, Z (some k) = X (some k) :=
    (hX.1.eventually (hWo.mem_nhds h0)).mono fun k hk => dite_eq_left hk
  have hZW (o : Option ℕ) : ((Z o).time : ℝ) ∈ W := by
    dsimp only [Z]
    split_ifs with hw
    · exact hw
    · exact (hne o).choose_spec
  exact ⟨Z, hz0, he, hZW, hX.congr_eventually (x := X) (y := Z) hz0.symm
    (he.mono fun _ hk => hk.symm)⟩
end RicciFlow.VolumeDichotomy
