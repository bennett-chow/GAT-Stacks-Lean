/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientEmbedding
import Mathlib.Logic.Small.Set
import Mathlib.Topology.MetricSpace.Kuratowski
/-! # Countable correspondence models inside the original complete ambients
Take closed separable envelopes of all available source images, then transfer them
to the source universe. All original times and embeddings are retained exactly.
-/
open MeasureTheory ProbabilityTheory Set TopologicalSpace
universe u v w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
private def imageAt (C : Correspondence.{u, v} F A) (i : ι) (t : A) : Set (C.Space t) := by
  classical
  exact if h : t.val ∈ C.times i then range (C.embedding i ⟨t, h⟩) else ∅
private theorem imageAt_separable (C : Correspondence.{u, v} F A) (i : ι) (t : A) :
    IsSeparable (imageAt C i t) := by
  classical
  unfold imageAt
  split
  · exact isSeparable_range (C.continuous_embedding i _)
  · exact countable_empty.isSeparable
private theorem mem_imageAt (C : Correspondence.{u, v} F A) (i : ι) (t : C.times i)
    (x : (F i).Slice ⟨t, C.subset_domain i t.2⟩) :
    C.embedding i t x ∈ imageAt C i ⟨t, C.subset_ambient i t.2⟩ := by
  classical
  simp only [imageAt, dite_eq_left t.2]
  exact mem_range_self x

/-- A countably indexed correspondence in complete metric ambients has a complete
separable model in the source universe, with unchanged embedding times and an
actual ambient embedding back to the original correspondence. Empty image unions
and arbitrary source/ambient universes are included. -/
theorem exists_countable_model [Countable ι] (C : Correspondence.{u, v} F A)
    [∀ t, CompleteSpace (C.Space t)] :
    ∃ (D : Correspondence.{u, u} F A), (∀ i, D.times i = C.times i) ∧
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      Nonempty (AmbientEmbedding D C) := by
  classical
  let S (t : A) := closure (⋃ i, imageAt C i t)
  have hc (t : A) : IsComplete (S t) := isClosed_closure.isComplete
  have hs (t : A) : IsSeparable (S t) :=
    (IsSeparable.iUnion (fun i => imageAt_separable C i t)).closure
  let (t : A) : CompleteSpace (S t) := (hc t).completeSpace_coe
  let (t : A) : SeparableSpace (S t) := (hs t).separableSpace
  let (t : A) : Small.{u} (S t) :=
    small_of_injective (kuratowskiEmbedding.isometry (S t)).injective
  let T (t : A) := Shrink.{u} (S t)
  let e (t : A) : T t ≃ S t := (equivShrink (S t)).symm
  let (t : A) : MetricSpace (T t) := MetricSpace.induced (e t) (e t).injective inferInstance
  let f (t : A) : T t ≃ᵢ S t := { e t with isometry_toFun := fun _ _ => rfl }
  let (t : A) : CompleteSpace (T t) := (f t).completeSpace_iff.mpr inferInstance
  let (t : A) : SeparableSpace (T t) := (f t).isometry.isEmbedding.separableSpace
  let a (i : ι) (t : C.times i) (x : (F i).Slice ⟨t, C.subset_domain i t.2⟩) :
      T ⟨t, C.subset_ambient i t.2⟩ :=
    (f _).symm ⟨C.embedding i t x, by
      exact subset_closure (mem_iUnion.mpr ⟨i, mem_imageAt C i t x⟩)⟩
  have ha (i : ι) (t : C.times i) : Isometry (a i t) :=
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
