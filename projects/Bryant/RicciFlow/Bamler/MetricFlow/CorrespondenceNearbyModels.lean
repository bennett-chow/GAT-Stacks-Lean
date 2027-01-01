/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Correspondence
import RicciFlow.MeasureTheory.GromovWassersteinOne.CommonEmbedding
import RicciFlow.Topology.MetricSpace.FixedAmbientExtension
import RicciFlow.Bamler.MetricFlow.CorrespondencePaste
/-! # Exact correspondence extension preserving nearby spatial models -/
universe u v w
open Set Function
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {I : Bool → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B : Set ℝ}
private structure NearbyFiber (C : Correspondence.{u, v} F B)
    (hA : ∀ i, A ⊆ I i) (hC : C.IsFullyDefinedOn B) (τ : (A \ B : Set ℝ) → B)
    (a : ∀ t : (A \ B : Set ℝ), Metric.CommonEmbedding
      ((F false).Slice ⟨t,hA false t.2.1⟩)
      ((F false).Slice ⟨τ t,C.subset_domain false (hC false (τ t).2)⟩))
    (b : ∀ t : (A \ B : Set ℝ), Metric.CommonEmbedding
      ((F true).Slice ⟨t,hA true t.2.1⟩)
      ((F true).Slice ⟨τ t,C.subset_domain true (hC true (τ t).2)⟩))
    (t : (A \ B : Set ℝ)) where
  Space : Type v
  metric : MetricSpace Space
  old : C.Space (τ t) → Space
  left : (F false).Slice ⟨t,hA false t.2.1⟩ → Space
  right : (F true).Slice ⟨t,hA true t.2.1⟩ → Space
  old_isometry : Isometry old
  left_isometry : Isometry left
  right_isometry : Isometry right
  left_cost : ∀ x y, edist (left x)
    (old (C.embedding false ⟨τ t,hC false (τ t).2⟩ y)) = edist ((a t).left x) ((a t).right y)
  right_cost : ∀ x y, edist (right x)
    (old (C.embedding true ⟨τ t,hC true (τ t).2⟩ y)) = edist ((b t).left x) ((b t).right y)
attribute [instance] NearbyFiber.metric

/-- Build actual new-time ambient slices from supplied nearby models, with
one copy of each old ambient and BOTH cross costs preserved exactly. The
original ambient universe is unchanged, with no completeness requirement. -/
theorem exists_new_time_correspondence
    (C : Correspondence.{u, v} F B) (hA : ∀ i, A ⊆ I i) (hC : C.IsFullyDefinedOn B)
    (τ : (A \ B : Set ℝ) → B)
    (a : ∀ t : (A \ B : Set ℝ), Metric.CommonEmbedding
      ((F false).Slice ⟨t,hA false t.2.1⟩)
      ((F false).Slice ⟨τ t,C.subset_domain false (hC false (τ t).2)⟩))
    (b : ∀ t : (A \ B : Set ℝ), Metric.CommonEmbedding
      ((F true).Slice ⟨t,hA true t.2.1⟩)
      ((F true).Slice ⟨τ t,C.subset_domain true (hC true (τ t).2)⟩)) :
    ∃ D : Correspondence.{u, v} F (A \ B), ∃ hD : D.IsFullyDefinedOn (A \ B),
      ∀ t : (A \ B : Set ℝ), ∃ e : C.Space (τ t) → D.Space t,
        Isometry e ∧
        (∀ x y, edist (D.embedding false ⟨t,hD false t.2⟩ x)
          (e (C.embedding false ⟨τ t,hC false (τ t).2⟩ y)) =
            edist ((a t).left x) ((a t).right y)) ∧
        (∀ x y, edist (D.embedding true ⟨t,hD true t.2⟩ x)
          (e (C.embedding true ⟨τ t,hC true (τ t).2⟩ y)) =
            edist ((b t).left x) ((b t).right y)) := by
  classical
  have hex (t : (A \ B : Set ℝ)) : Nonempty (NearbyFiber C hA hC τ a b t) := by
    obtain ⟨W,m,e,i,j,he,hi,hj,ha,hb⟩ := Metric.exists_extend_two_common_embeddings
      (a t) (b t) (C.embedding false ⟨τ t,hC false (τ t).2⟩)
      (C.embedding true ⟨τ t,hC true (τ t).2⟩)
      (C.isometry_embedding false _) (C.isometry_embedding true _)
    exact ⟨⟨W,m,e,i,j,he,hi,hj,ha,hb⟩⟩
  let M (t : (A \ B : Set ℝ)) := Classical.choice (hex t)
  let emb (i : Bool) (t : (A \ B : Set ℝ)) : (F i).Slice ⟨t,hA i t.2.1⟩ → (M t).Space :=
    match i with
    | false => (M t).left
    | true => (M t).right
  have hemb (i : Bool) (t : (A \ B : Set ℝ)) : Isometry (emb i t) := by
    cases i
    · exact (M t).left_isometry
    · exact (M t).right_isometry
  let D : Correspondence.{u, v} F (A \ B) := {
    Space := fun t => (M t).Space
    metric := fun t => (M t).metric
    times := fun _ => A \ B
    subset_domain := fun i _ ht => hA i ht.1
    subset_ambient := fun _ => subset_rfl
    embedding := emb
    isometry_embedding := hemb }
  exact ⟨D, fun _ => subset_rfl, fun t =>
    ⟨(M t).old, (M t).old_isometry, (M t).left_cost, (M t).right_cost⟩⟩

/-- Extend the old correspondence by EXACT equality on restriction, while
preserving both supplied nearby-model costs in actual new ambients. Every
original source time in A has its actual embedding in the resulting object. -/
theorem exists_exact_extension_of_nearby_models
    (C : Correspondence.{u, v} F B) (hBA : B ⊆ A)
    (hA : ∀ i, A ⊆ I i) (hC : C.IsFullyDefinedOn B)
    (τ : (A \ B : Set ℝ) → B)
    (a : ∀ t : (A \ B : Set ℝ), Metric.CommonEmbedding
      ((F false).Slice ⟨t,hA false t.2.1⟩)
      ((F false).Slice ⟨τ t,C.subset_domain false (hC false (τ t).2)⟩))
    (b : ∀ t : (A \ B : Set ℝ), Metric.CommonEmbedding
      ((F true).Slice ⟨t,hA true t.2.1⟩)
      ((F true).Slice ⟨τ t,C.subset_domain true (hC true (τ t).2)⟩)) :
    ∃ E : Correspondence.{u, v} F A, ∃ hE : E.IsFullyDefinedOn A,
      E.restrictTime hBA = C ∧
      ∀ t : (A \ B : Set ℝ), ∃ e : C.Space (τ t) → E.Space ⟨t,t.2.1⟩,
        Isometry e ∧
        (∀ x y, edist (E.embedding false ⟨t,hE false t.2.1⟩ x)
          (e (C.embedding false ⟨τ t,hC false (τ t).2⟩ y)) =
            edist ((a t).left x) ((a t).right y)) ∧
        (∀ x y, edist (E.embedding true ⟨t,hE true t.2.1⟩ x)
          (e (C.embedding true ⟨τ t,hC true (τ t).2⟩ y)) =
            edist ((b t).left x) ((b t).right y)) := by
  classical
  obtain ⟨D,hD,hmodels⟩ := C.exists_new_time_correspondence hA hC τ a b
  obtain ⟨E,htimes,hold,hnew⟩ := C.exists_exact_paste D hBA
  have hE : E.IsFullyDefinedOn A := by
    intro i t ht
    rw [htimes i]
    by_cases hB : t ∈ B
    · exact Or.inl (hC i hB)
    · exact Or.inr (hD i ⟨ht,hB⟩)
  refine ⟨E,hE,hold,?_⟩
  subst D
  intro t
  obtain ⟨e,he,ha,hb⟩ := hmodels t
  exact ⟨e,he,ha,hb⟩
end Bamler.MetricFlow.Correspondence
