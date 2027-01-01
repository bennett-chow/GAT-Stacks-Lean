/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Correspondence
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.SplitIfs
/-! # Exact pasting of correspondences on old and new times -/
universe u v w
open Set Function
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
private theorem ext_heq {C D : Correspondence.{u, v} F A}
    (hs : C.Space = D.Space) (hm : HEq C.metric D.metric)
    (ht : C.times = D.times) (he : HEq C.embedding D.embedding) : C = D := by
  cases C
  cases D
  simp only [Correspondence.mk.injEq]
  exact ⟨hs, hm, ht, he⟩

private structure PasteFiber (t : ℝ) where
  Space : Type v
  metric : MetricSpace Space
  times : Set ι
  domain : ∀ i ∈ times, t ∈ I i
  embedding : ∀ (i : ι) (h : i ∈ times), (F i).Slice ⟨t, domain i h⟩ → Space
  isometry : ∀ i h, Isometry (embedding i h)
attribute [instance] PasteFiber.metric

private theorem metric_heq {t : ℝ} {P Q : PasteFiber (F := F) t} (h : P = Q) :
    HEq P.metric Q.metric := by cases h; rfl
private theorem embedding_heq {t : ℝ} {P Q : PasteFiber (F := F) t} (h : P = Q)
    (i : ι) (hP : i ∈ P.times) (hQ : i ∈ Q.times) :
    HEq (P.embedding i hP) (Q.embedding i hQ) := by cases h; rfl

private def oldFiber (C : Correspondence.{u, v} F B) (t : B) : PasteFiber (F := F) t where
  Space := C.Space t
  metric := C.metric t
  times := {i | (t : ℝ) ∈ C.times i}
  domain i h := C.subset_domain i h
  embedding i h := C.embedding i ⟨t,h⟩
  isometry i h := C.isometry_embedding i ⟨t,h⟩

private def pastedFiber (C : Correspondence.{u, v} F B)
    (D : Correspondence.{u, v} F (A \ B)) (t : A) : PasteFiber (F := F) t := by
  classical
  exact if h : (t : ℝ) ∈ B then oldFiber C ⟨t,h⟩ else oldFiber D ⟨t,t.2,h⟩

private def pasted (C : Correspondence.{u, v} F B)
    (D : Correspondence.{u, v} F (A \ B)) (hBA : B ⊆ A) : Correspondence.{u, v} F A where
  Space t := (pastedFiber C D t).Space
  metric t := (pastedFiber C D t).metric
  times i := C.times i ∪ D.times i
  subset_domain i := union_subset (C.subset_domain i) (D.subset_domain i)
  subset_ambient i := union_subset ((C.subset_ambient i).trans hBA)
    ((D.subset_ambient i).trans sdiff_subset)
  embedding i t := by
    classical
    have ht : i ∈ (pastedFiber C D ⟨t, Or.elim t.2
        (fun h => hBA (C.subset_ambient i h)) (fun h => (D.subset_ambient i h).1)⟩).times := by
      dsimp only [pastedFiber]
      split_ifs with h
      · change (t : ℝ) ∈ C.times i
        rcases t.2 with ht | ht
        · exact ht
        · exact False.elim ((D.subset_ambient i ht).2 h)
      · change (t : ℝ) ∈ D.times i
        rcases t.2 with ht | ht
        · exact False.elim (h (C.subset_ambient i ht))
        · exact ht
    exact (pastedFiber C D _).embedding i ht
  isometry_embedding i t := by
    classical
    dsimp
    exact (pastedFiber C D _).isometry _ _

/-- Paste a given correspondence with one on the new times, preserving the
old correspondence by EXACT equality after restriction, including arbitrary
old ambient spaces and partially defined embedding domains. -/
theorem exists_exact_paste (C : Correspondence.{u, v} F B)
    (D : Correspondence.{u, v} F (A \ B)) (hBA : B ⊆ A) :
    ∃ E : Correspondence.{u, v} F A,
      (∀ i, E.times i = C.times i ∪ D.times i) ∧ E.restrictTime hBA = C ∧
      E.restrictTime (show A \ B ⊆ A from sdiff_subset) = D := by
  classical
  have htimes (i : ι) : ((pasted C D hBA).restrictTime hBA).times i = C.times i := by
    ext t
    constructor
    · rintro ⟨h,hB⟩
      rcases h with h | h
      · exact h
      · exact False.elim ((D.subset_ambient i h).2 hB)
    · intro h
      exact ⟨Or.inl h, C.subset_ambient i h⟩
  have hnew (i : ι) :
      ((pasted C D hBA).restrictTime (show A \ B ⊆ A from sdiff_subset)).times i = D.times i := by
    ext t
    constructor
    · rintro ⟨h,hB⟩
      rcases h with h | h
      · exact False.elim (hB.2 (C.subset_ambient i h))
      · exact h
    · intro h
      exact ⟨Or.inr h, D.subset_ambient i h⟩
  refine ⟨pasted C D hBA, fun _ => rfl, ?_, ?_⟩
  · apply ext_heq
    · funext t
      simp only [restrictTime, pasted, pastedFiber, dite_eq_left t.2, oldFiber]
    · apply Function.hfunext rfl
      intro t t' he
      obtain rfl := eq_of_heq he
      have hf : pastedFiber C D ⟨t, hBA t.2⟩ = oldFiber C t := by
        exact dite_eq_left t.2
      exact metric_heq hf
    · exact funext htimes
    · apply Function.hfunext rfl
      intro i i' hi
      obtain rfl := eq_of_heq hi
      refine Function.hfunext (congrArg (fun S : Set ℝ => ↥S) (htimes i)) ?_
      intro s t hst
      have hv : (s : ℝ) = t := (Subtype.heq_iff_coe_eq (fun _ => by rw [htimes i])).mp hst
      obtain ⟨s,hs⟩ := s
      obtain ⟨t,ht⟩ := t
      dsimp at hv
      subst t
      have hf : pastedFiber C D ⟨s, hBA (C.subset_ambient i ht)⟩ =
          oldFiber C ⟨s, C.subset_ambient i ht⟩ := by
        exact dite_eq_left (C.subset_ambient i ht)
      exact embedding_heq hf i _ ht
  · apply ext_heq
    · funext t
      simp only [restrictTime, pasted, pastedFiber, dite_eq_right t.2.2, oldFiber]
    · apply Function.hfunext rfl
      intro t t' he
      obtain rfl := eq_of_heq he
      have hf : pastedFiber C D ⟨t, t.2.1⟩ = oldFiber D t := by
        exact dite_eq_right t.2.2
      exact metric_heq hf
    · exact funext hnew
    · apply Function.hfunext rfl
      intro i i' hi
      obtain rfl := eq_of_heq hi
      refine Function.hfunext (congrArg (fun S : Set ℝ => ↥S) (hnew i)) ?_
      intro s t hst
      have hv : (s : ℝ) = t := (Subtype.heq_iff_coe_eq (fun _ => by rw [hnew i])).mp hst
      obtain ⟨s,hs⟩ := s
      obtain ⟨t,ht⟩ := t
      dsimp at hv
      subst t
      have hf : pastedFiber C D ⟨s, (D.subset_ambient i ht).1⟩ =
          oldFiber D ⟨s, D.subset_ambient i ht⟩ := by
        exact dite_eq_right (D.subset_ambient i ht).2
      exact embedding_heq hf i _ ht
end Bamler.MetricFlow.Correspondence
