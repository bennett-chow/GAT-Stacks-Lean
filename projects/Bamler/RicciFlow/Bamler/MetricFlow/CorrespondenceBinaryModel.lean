/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientEmbedding
import Mathlib.Logic.Small.Set
/-! # Whole binary correspondence reduction across carrier universes
At each ambient time take the union of the available actual source images,
then transfer its complete separable metric to a carrier in the source universe.
Every original embedding time and point map is retained, including singly
embedded times and empty ambient image unions.
-/
open MeasureTheory ProbabilityTheory Set TopologicalSpace
universe u v
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {I : Bool → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
private def imageAt (C : Correspondence.{u, v} F A) (i : Bool) (t : A) : Set (C.Space t) := by
  classical
  exact if h : t.val ∈ C.times i then range (C.embedding i ⟨t, h⟩) else ∅
private theorem imageAt_complete (C : Correspondence.{u, v} F A) (i : Bool) (t : A) :
    IsComplete (imageAt C i t) := by
  classical
  unfold imageAt
  split
  · exact (C.isometry_embedding i _).isUniformInducing.isComplete_range
  · exact isCompact_empty.isComplete
private theorem imageAt_separable (C : Correspondence.{u, v} F A) (i : Bool) (t : A) :
    IsSeparable (imageAt C i t) := by
  classical
  unfold imageAt
  split
  · exact isSeparable_range (C.continuous_embedding i _)
  · exact countable_empty.isSeparable
private instance imageAt_small (C : Correspondence.{u, v} F A) (i : Bool) (t : A) :
    Small.{u} (imageAt C i t) := by
  classical
  unfold imageAt
  split <;> infer_instance
private theorem mem_imageAt (C : Correspondence.{u, v} F A) (i : Bool) (t : C.times i)
    (x : (F i).Slice ⟨t, C.subset_domain i t.2⟩) :
    C.embedding i t x ∈ imageAt C i ⟨t, C.subset_ambient i t.2⟩ := by
  classical
  simp only [imageAt, dite_eq_left t.2]
  exact mem_range_self x

/-- A binary correspondence in any ambient universe has a complete separable
model in the source universe. Every embedding time is unchanged, and an actual
ambient embedding back to the given correspondence commutes with both maps. -/
theorem exists_binary_model (C : Correspondence.{u, v} F A) :
    ∃ (D : Correspondence.{u, u} F A), (∀ i, D.times i = C.times i) ∧
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      Nonempty (AmbientEmbedding D C) := by
  classical
  let S (t : A) := imageAt C false t ∪ imageAt C true t
  have hc (t : A) : IsComplete (S t) := (imageAt_complete C false t).union
    (imageAt_complete C true t)
  have hs (t : A) : IsSeparable (S t) := (imageAt_separable C false t).union
    (imageAt_separable C true t)
  let (t : A) : CompleteSpace (S t) := (hc t).completeSpace_coe
  let (t : A) : SeparableSpace (S t) := (hs t).separableSpace
  let (t : A) : Small.{u} (S t) := inferInstanceAs
    (Small.{u} ↥(imageAt C false t ∪ imageAt C true t))
  let T (t : A) := Shrink.{u} (S t)
  let e (t : A) : T t ≃ S t := (equivShrink (S t)).symm
  let (t : A) : MetricSpace (T t) := MetricSpace.induced (e t) (e t).injective inferInstance
  let f (t : A) : T t ≃ᵢ S t := { e t with isometry_toFun := fun _ _ => rfl }
  let (t : A) : CompleteSpace (T t) := (f t).completeSpace_iff.mpr inferInstance
  let (t : A) : SeparableSpace (T t) := (f t).isometry.isEmbedding.separableSpace
  let a (i : Bool) (t : C.times i) (x : (F i).Slice ⟨t, C.subset_domain i t.2⟩) :
      T ⟨t, C.subset_ambient i t.2⟩ :=
    (f _).symm ⟨C.embedding i t x, by
      cases i
      · exact Or.inl (mem_imageAt C false t x)
      · exact Or.inr (mem_imageAt C true t x)⟩
  have ha (i : Bool) (t : C.times i) : Isometry (a i t) :=
    (f _).symm.isometry.comp (fun x y => C.isometry_embedding i t x y)
  let D : Correspondence.{u, u} F A :=
    ⟨T, inferInstance, C.times, C.subset_domain, C.subset_ambient, a, ha⟩
  refine ⟨D, fun _ => rfl, fun _ => inferInstance, fun _ => inferInstance, ?_⟩
  exact ⟨{
    times_subset := fun _ => Subset.rfl
    map := fun t x => (f t x : C.Space t)
    isometry_map := fun t => isometry_subtype_coe.comp (f t).isometry
    map_embedding := fun _ _ _ => congrArg Subtype.val ((f _).apply_symm_apply _) }⟩
end Bamler.MetricFlow.Correspondence
