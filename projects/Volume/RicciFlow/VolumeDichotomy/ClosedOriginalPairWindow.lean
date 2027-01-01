/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithinWindows

/-! # Compact-window convergence for the original comparison

Use the restriction of the prescribed ambient embeddings in the compactness
pin. The proof specializes the compact-window transfer in
BamlerStructure 1ff54d76, PairConvergenceRestriction. It preserves each
coupling and exceptional set on compact intervals of the smaller window.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlowPair
open scoped ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u v
/-- On a window contained in the restriction, transfer the actual comparison
with the SAME exceptional set, coupling measures and positive radius. -/
private def restrictPairWindow {I : Option ℕ → Set ℝ}
    (P : ∀ i, MetricFlowPair.{u} (I i)) {A W L J : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A)
    {i j : Option ℕ} {r : ℝ} (hLW : L ⊆ W)
    (D : (C.restrictTime (inter_subset_left : A ∩ L ⊆ A)).AdmissibleComparison
      i j (P i).conjugate (P j).conjugate (J ∩ L) r) :
    ((restrictCorrespondence (P := P) C W).restrictTime
      (inter_subset_left : (A ∩ W) ∩ L ⊆ A ∩ W)).AdmissibleComparison
      i j ((P i).restrict (inter_subset_left : I i ∩ W ⊆ I i)).conjugate
      ((P j).restrict (inter_subset_left : I j ∩ W ⊆ I j)).conjugate ((J ∩ W) ∩ L) r := by
  have hgood (t : ℝ) (ht : t ∈ ((A ∩ W) ∩ L) \ D.exceptional) :
      t ∈ (A ∩ L) \ D.exceptional := ⟨⟨ht.1.1.1, ht.1.2⟩, ht.2⟩
  have hdef (t : ℝ) (ht : t ∈ ((A ∩ W) ∩ L) \ D.exceptional) :
      t ∈ ((restrictCorrespondence (P := P) C W).restrictTime
        (inter_subset_left : (A ∩ W) ∩ L ⊆ A ∩ W)).commonTimes i j := by
    have hc := D.defined (hgood t ht)
    constructor
    · exact ⟨⟨⟨hc.1.1, ⟨⟨(P i).subset (C.subset_domain _ hc.1.1), ht.1.1.2⟩,
        C.subset_domain _ hc.1.1⟩⟩, ht.1.1⟩, ht.1⟩
    · exact ⟨⟨⟨hc.2.1, ⟨⟨(P j).subset (C.subset_domain _ hc.2.1), ht.1.1.2⟩,
        C.subset_domain _ hc.2.1⟩⟩, ht.1.1⟩, ht.1⟩
  exact {
    positive := D.positive
    exceptional := D.exceptional
    measurable_exceptional := D.measurable_exceptional
    exceptional_subset := fun t ht =>
      ⟨⟨(D.exceptional_subset ht).1, hLW (D.exceptional_subset ht).2⟩,
        (D.exceptional_subset ht).2⟩
    retained := fun t ht =>
      ⟨⟨⟨(D.retained ⟨ht.1.1, ht.2⟩).1.1, ht.1.2⟩, ht.2⟩,
        (D.retained ⟨ht.1.1, ht.2⟩).2⟩
    defined := hdef
    coupling := fun t => D.coupling ⟨t, hgood t t.2⟩
    isCoupling := fun t => D.isCoupling ⟨t, hgood t t.2⟩
    volume_le := D.volume_le
    kernel_cost_le := fun s t hst =>
      D.kernel_cost_le ⟨s, hgood s s.2⟩ ⟨t, hgood t t.2⟩ hst }

/-- Restricting actual pairs cannot increase the within-distance on a window
contained in the restriction. No measurability of the restriction is needed. -/
private theorem fDistanceWithin_restrictPairs_window_le {I : Option ℕ → Set ℝ}
    (P : ∀ i, MetricFlowPair.{u} (I i)) {A W L J : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A)
    (i j : Option ℕ) (hLW : L ⊆ W) :
    ((restrictCorrespondence (P := P) C W).restrictTime
      (inter_subset_left : (A ∩ W) ∩ L ⊆ A ∩ W)).fDistanceWithin
      i j ((P i).restrict (inter_subset_left : I i ∩ W ⊆ I i)).conjugate
      ((P j).restrict (inter_subset_left : I j ∩ W ⊆ I j)).conjugate ((J ∩ W) ∩ L) ≤
    (C.restrictTime (inter_subset_left : A ∩ L ⊆ A)).fDistanceWithin
      i j (P i).conjugate (P j).conjugate (J ∩ L) :=
  MetricFlow.Correspondence.le_fDistanceWithin fun _ D =>
    MetricFlow.Correspondence.fDistanceWithin_le_of_comparison (restrictPairWindow P C hLW D)

/-- Compact-interval convergence passes to the actual pairs restricted to any
common time set, in their canonical restricted correspondence. -/
theorem originalPairWindow_converges {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) (W : Set ℝ) :
    ConvergesWithinOnCompacts
      (fun o => (P o).restrict (inter_subset_left : I o ∩ W ⊆ I o))
      (restrictCorrespondence (P := P) C W) (J ∩ W) := by
  refine (convergesWithinOnCompacts_iff _ _ _).mpr fun a b hab => ?_
  have hI : Icc a b ⊆ I none := fun t ht => (hab ht).1
  have hW : Icc a b ⊆ W := fun t ht => (hab ht).2
  obtain ⟨hnull, hincl, hlim⟩ := h a b hI
  refine ⟨?_, ?_, ?_⟩
  · apply measure_mono_null (t := Icc a b \ A) _ hnull
    exact fun t ht => ⟨ht.1, fun hA => ht.2 ⟨hA, hW ht.1⟩⟩
  · exact hincl.mono fun _ hn t ht => ⟨hn.1 ht, hW ht⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => fDistanceWithin_restrictPairs_window_le P C (some n) none hW)

end RicciFlow.VolumeDichotomy
