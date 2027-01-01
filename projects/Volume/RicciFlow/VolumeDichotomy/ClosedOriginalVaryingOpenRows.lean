/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPairWindow

/-! # Restricting the original comparisons to expanding source intervals

Each row may have a different time domain. On every compact interval of
the limiting domain the original admissible comparisons eventually restrict
with their exceptional sets, kernels, couplings and ambient embeddings intact.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlowPair
open scoped ENNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I U : Option ℕ → Set ℝ} {A : Set ℝ}
  (P : ∀ o, MetricFlowPair.{u} (I o))
  (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
  (hU : ∀ o, U o ⊆ I o) (hA : U none ⊆ A)

/-- Restrict each physical row separately; at the limit retain its full
specified open time domain. -/
def originalRestrictedRowCorrespondence :
    MetricFlow.Correspondence.{u, v} (fun o => ((P o).restrict (hU o)).flow) (U none) :=
  C.truncate (fun o => U o ∩ (P o).times) (fun _ => inter_subset_right) hA

/-- On a compact window present on both rows, use the original coupling on
every good time, and retain exactly the original distinguished times. -/
private def originalRowWindowComparison {n : ℕ} {L J : Set ℝ} {r : ℝ}
    (h₀ : L ⊆ U none) (hn : L ⊆ U (some n))
    (D : (C.restrictTime (inter_subset_left : A ∩ L ⊆ A)).AdmissibleComparison
      (some n) none (P (some n)).conjugate (P none).conjugate (J ∩ L) r) :
    ((originalRestrictedRowCorrespondence P C hU hA).restrictTime
      (inter_subset_left : U none ∩ L ⊆ U none)).AdmissibleComparison (some n) none
      ((P (some n)).restrict (hU (some n))).conjugate ((P none).restrict (hU none)).conjugate
      (J ∩ L) r := by
  have good (t : ℝ) (ht : t ∈ (U none ∩ L) \ D.exceptional) :
      t ∈ (A ∩ L) \ D.exceptional := ⟨⟨hA ht.1.1, ht.1.2⟩, ht.2⟩
  refine {
    positive := D.positive
    exceptional := D.exceptional
    measurable_exceptional := D.measurable_exceptional
    exceptional_subset := fun _ ht => ⟨h₀ (D.exceptional_subset ht).2, (D.exceptional_subset ht).2⟩
    retained := fun _ ht => ⟨⟨h₀ ht.2, ht.2⟩, (D.retained ht).2⟩
    defined := ?_
    coupling := fun t => D.coupling ⟨t, good t t.2⟩
    isCoupling := fun t => D.isCoupling ⟨t, good t t.2⟩
    volume_le := D.volume_le
    kernel_cost_le := fun s t hst => D.kernel_cost_le ⟨s, good s s.2⟩ ⟨t, good t t.2⟩ hst }
  intro t ht
  obtain ⟨hs, hl⟩ := D.defined (good t ht)
  exact ⟨⟨⟨⟨hs.1, hn ht.1.2, C.subset_domain _ hs.1⟩, ht.1.1⟩, ht.1⟩,
    ⟨⟨⟨hl.1, ht.1.1, C.subset_domain _ hl.1⟩, ht.1.1⟩, ht.1⟩⟩

/-- Compact-interval convergence on the full limiting domain survives varying
row truncations when each compact interval is eventually present. The index
sequence and comparison embeddings are the original ones. -/
theorem originalVaryingRows_converge {J : Set ℝ} (h : ConvergesWithinOnCompacts P C J)
    (hcover : ∀ a b : ℝ, Icc a b ⊆ U none → ∀ᶠ n in atTop, Icc a b ⊆ U (some n)) :
    ConvergesWithinOnCompacts (fun o => (P o).restrict (hU o))
      (originalRestrictedRowCorrespondence P C hU hA) J := by
  refine (convergesWithinOnCompacts_iff _ _ _).mpr fun a b hab => ?_
  have hc := hcover a b hab
  have hlim := (h a b (hab.trans (hU none))).2.2
  refine ⟨by rw [sdiff_eq_empty.mpr hab, measure_empty], hc, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hc] with n hn
  exact MetricFlow.Correspondence.le_fDistanceWithin fun _ D =>
    MetricFlow.Correspondence.fDistanceWithin_le_of_comparison
      (originalRowWindowComparison P C hU hA hab hn D)

end RicciFlow.VolumeDichotomy
