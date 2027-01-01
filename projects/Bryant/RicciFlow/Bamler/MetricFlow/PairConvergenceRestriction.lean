/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairConvergenceCompact
import RicciFlow.Bamler.MetricFlow.CorrespondenceTruncation
/-! # Compact convergence of actual restricted metric flow pairs
The restricted correspondence retains the original ambient slices and embeddings.
On a window lying in the restriction, actual comparisons keep their exceptional
sets and couplings. This transfers compact convergence without changing its radii.
-/
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v w
noncomputable section
namespace Bamler.MetricFlowPair
/-- Restrict the actual pairs and correspondence to a common time window,
retaining the original ambient slices, embeddings and distinguished measures. -/
def restrictIndexedCorrespondence {ι : Type w} {I : ι → Set ℝ}
    (P : ∀ i, MetricFlowPair.{u} (I i)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A) (W : Set ℝ) :
    MetricFlow.Correspondence.{u, v}
      (fun i => ((P i).restrict (inter_subset_left : I i ∩ W ⊆ I i)).flow) (A ∩ W) :=
  C.truncate (fun i => (I i ∩ W) ∩ (P i).times) (fun _ => inter_subset_right) inter_subset_left

/-- On a window contained in the restriction, transfer the actual comparison
with the SAME exceptional set, coupling measures and positive radius. -/
def restrictPairWindow {ι : Type w} {I : ι → Set ℝ}
    (P : ∀ i, MetricFlowPair.{u} (I i)) {A W L J : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A)
    {i j : ι} {r : ℝ} (hLW : L ⊆ W)
    (D : (C.restrictTime (inter_subset_left : A ∩ L ⊆ A)).AdmissibleComparison
      i j (P i).conjugate (P j).conjugate (J ∩ L) r) :
    ((restrictIndexedCorrespondence P C W).restrictTime
      (inter_subset_left : (A ∩ W) ∩ L ⊆ A ∩ W)).AdmissibleComparison
      i j ((P i).restrict (inter_subset_left : I i ∩ W ⊆ I i)).conjugate
      ((P j).restrict (inter_subset_left : I j ∩ W ⊆ I j)).conjugate ((J ∩ W) ∩ L) r := by
  have hgood (t : ℝ) (ht : t ∈ ((A ∩ W) ∩ L) \ D.exceptional) :
      t ∈ (A ∩ L) \ D.exceptional := ⟨⟨ht.1.1.1, ht.1.2⟩, ht.2⟩
  have hdef (t : ℝ) (ht : t ∈ ((A ∩ W) ∩ L) \ D.exceptional) :
      t ∈ ((restrictIndexedCorrespondence P C W).restrictTime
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
theorem fDistanceWithin_restrictPairs_window_le {ι : Type w} {I : ι → Set ℝ}
    (P : ∀ i, MetricFlowPair.{u} (I i)) {A W L J : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A)
    (i j : ι) (hLW : L ⊆ W) :
    ((restrictIndexedCorrespondence P C W).restrictTime
      (inter_subset_left : (A ∩ W) ∩ L ⊆ A ∩ W)).fDistanceWithin
      i j ((P i).restrict (inter_subset_left : I i ∩ W ⊆ I i)).conjugate
      ((P j).restrict (inter_subset_left : I j ∩ W ⊆ I j)).conjugate ((J ∩ W) ∩ L) ≤
    (C.restrictTime (inter_subset_left : A ∩ L ⊆ A)).fDistanceWithin
      i j (P i).conjugate (P j).conjugate (J ∩ L) :=
  MetricFlow.Correspondence.le_fDistanceWithin fun _ D =>
    MetricFlow.Correspondence.fDistanceWithin_le_of_comparison (restrictPairWindow P C hLW D)

/-- Compact-interval convergence passes to the actual pairs restricted to any
common time set, in their canonical restricted correspondence. -/
theorem ConvergesWithinOnCompacts.restrict {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithinOnCompacts P C J) (W : Set ℝ) :
    ConvergesWithinOnCompacts
      (fun o => (P o).restrict (inter_subset_left : I o ∩ W ⊆ I o))
      (restrictIndexedCorrespondence P C W) (J ∩ W) := by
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

end Bamler.MetricFlowPair
