/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SingletonTerminalConvergence
/-! # Singleton-time insertion and arbitrary reindexing
Compare the actual original and inserted correspondences after any index map.
No definitional commutation of the ambient-fiber constructions is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal Topology
universe u v w
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A W J : Set ℝ}
  (C : Correspondence.{u, v} F A) (T : ℝ) (hTA : T ∈ A)
  (hI : ∀ i, T ∈ I i) (hsub : ∀ i, Subsingleton ((F i).Slice ⟨T, hI i⟩))
  (f : Option ℕ → ι)

private theorem reindexed_window_iff (hTW : T ∉ W)
    (S : Option ℕ → Set ℝ) (hS : ∀ o, S o ⊆ I (f o))
    (μ : ∀ o, ((F (f o)).restrict (hS o)).ConjugateHeatFlow) :
    ConjugateFlowConvergesWithin
      (((C.insertPoint T subset_rfl hTA hI hsub).reindex f).restrictTime
        (inter_subset_left : A ∩ W ⊆ A)) S hS μ J ↔
    ConjugateFlowConvergesWithin
      ((C.reindex f).restrictTime (inter_subset_left : A ∩ W ⊆ A)) S hS μ J := by
  constructor
  · rintro ⟨hJ, hJn, E, hE, hdomains, hvol, hcost⟩
    refine ⟨hJ, hJn, E, hE, ?_, hvol, ?_⟩
    · filter_upwards [hdomains] with k hk
      refine ⟨hk.1, hk.2.1, ?_⟩
      intro t ht
      have hct := hk.2.2 ht
      have htT : t ≠ T := fun he => hTW (he ▸ hct.1.2.2)
      exact ⟨⟨hct.1.1.resolve_left htT, hct.1.2⟩,
        ⟨hct.2.1.resolve_left htT, hct.2.2⟩⟩
    · intro ε hε
      filter_upwards [hcost ε hε] with k hk t hkt h0t hct htE
      have htT : t ≠ T := fun he => hTW (he ▸ hct.1.2.2)
      have hnew : t ∈ (((C.insertPoint T subset_rfl hTA hI hsub).reindex f).restrictTime
          (inter_subset_left : A ∩ W ⊆ A)).commonTimes (some k) none :=
        ⟨⟨Or.inr hct.1.1, hct.1.2⟩, ⟨Or.inr hct.2.1, hct.2.2⟩⟩
      have heq := C.insertPoint_wassersteinOnePrimal_eq_of_ne T hTA hI hsub
        (f (some k)) (f none) ⟨t, hct.1.1, hct.2.1⟩ htT
        ((μ (some k)).probability ⟨t, hkt⟩) ((μ none).probability ⟨t, h0t⟩)
      exact heq.symm.trans_le (hk t hkt h0t hnew htE)
  · rintro ⟨hJ, hJn, E, hE, hdomains, hvol, hcost⟩
    refine ⟨hJ, hJn, E, hE, ?_, hvol, ?_⟩
    · filter_upwards [hdomains] with k hk
      refine ⟨hk.1, hk.2.1, ?_⟩
      intro t ht
      have hct := hk.2.2 ht
      exact ⟨⟨Or.inr hct.1.1, hct.1.2⟩, ⟨Or.inr hct.2.1, hct.2.2⟩⟩
    · intro ε hε
      filter_upwards [hcost ε hε] with k hk t hkt h0t hct htE
      have htT : t ≠ T := fun he => hTW (he ▸ hct.1.2.2)
      have hold : t ∈ ((C.reindex f).restrictTime
          (inter_subset_left : A ∩ W ⊆ A)).commonTimes (some k) none :=
        ⟨⟨hct.1.1.resolve_left htT, hct.1.2⟩,
          ⟨hct.2.1.resolve_left htT, hct.2.2⟩⟩
      have heq := C.insertPoint_wassersteinOnePrimal_eq_of_ne T hTA hI hsub
        (f (some k)) (f none) ⟨t, hold.1.1, hold.2.1⟩ htT
        ((μ (some k)).probability ⟨t, hkt⟩) ((μ none).probability ⟨t, h0t⟩)
      exact heq.trans_le (hk t hkt h0t hold htE)

/-- Inserting one singleton time preserves and reflects actual point convergence
after every index map, when the limit time is at most the inserted time. -/
theorem pointConvergesWithin_reindex_insertPoint_iff_of_le
    (t : ∀ o, I (f o)) (x : ∀ o, (F (f o)).Slice (t o)) (ht : (t none : ℝ) ≤ T) :
    ((C.insertPoint T subset_rfl hTA hI hsub).reindex f).PointConvergesWithin
      t x (insert T J) ↔ (C.reindex f).PointConvergesWithin t x J := by
  unfold PointConvergesWithin MeasureConvergesWithin ConjugateFlowConvergesWithinOnCompacts
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hab
  have hTW : T ∉ Icc a b := by
    intro hT
    exact (lt_irrefl T) ((hab hT).2.trans_le ht)
  have heq : (insert T J) ∩ Icc a b = J ∩ Icc a b := by
    ext z
    constructor
    · rintro ⟨hz, hzw⟩
      rcases hz with rfl | hz
      · exact False.elim (hTW hzw)
      · exact ⟨hz, hzw⟩
    · exact fun hz => ⟨Or.inr hz.1, hz.2⟩
  rw [heq]
  exact reindexed_window_iff C T hTA hI hsub f hTW _ _ _
end Bamler.MetricFlow.Correspondence
