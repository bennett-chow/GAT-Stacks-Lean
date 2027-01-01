/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Correspondence
/-! # Ambient embeddings between correspondences
Actual ambient isometries commute with every supplied flow-slice embedding.
Embedding time domains may grow; the global ambient time set is unchanged.
-/
open Set
universe u v v' v'' w
noncomputable section
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
/-- A family of ambient isometries retaining all existing embedding times and maps. -/
structure AmbientEmbedding (C : Correspondence.{u, v} F A)
    (D : Correspondence.{u, v'} F A) where
  /-- Every original embedding time remains available. -/
  times_subset : ∀ i, C.times i ⊆ D.times i
  /-- The actual ambient map at each time. -/
  map : ∀ t, C.Space t → D.Space t
  /-- The ambient maps preserve distance. -/
  isometry_map : ∀ t, Isometry (map t)
  /-- Every actual source slice map commutes with the ambient map. -/
  map_embedding : ∀ (i : ι) (t : C.times i) (x : (F i).Slice ⟨t, C.subset_domain i t.2⟩),
    map ⟨t, C.subset_ambient i t.2⟩ (C.embedding i t x) =
      D.embedding i ⟨t, times_subset i t.2⟩ x
namespace AmbientEmbedding
variable {C : Correspondence.{u, v} F A} {D : Correspondence.{u, v'} F A}
  {E : Correspondence.{u, v''} F A}
/-- The identity ambient embedding retains all the original data. -/
def refl (C : Correspondence.{u, v} F A) : AmbientEmbedding C C where
  times_subset _ := Subset.rfl
  map _ := id
  isometry_map _ := isometry_id
  map_embedding _ _ _ := rfl
/-- Compose actual ambient embeddings and their commuting slice maps. -/
def comp (e : AmbientEmbedding C D) (f : AmbientEmbedding D E) : AmbientEmbedding C E where
  times_subset i := (e.times_subset i).trans (f.times_subset i)
  map t := f.map t ∘ e.map t
  isometry_map t := (f.isometry_map t).comp (e.isometry_map t)
  map_embedding i t x :=
    (congrArg (f.map ⟨t, C.subset_ambient i t.2⟩) (e.map_embedding i t x)).trans
      (f.map_embedding i ⟨t, e.times_subset i t.2⟩ x)
/-- Identity acts by the identity map at each actual time. -/
@[simp] theorem refl_map (C : Correspondence.{u, v} F A) (t : A) :
    (refl C).map t = id := rfl
/-- Composition uses exactly the composite of the supplied ambient maps. -/
@[simp] theorem comp_map (e : AmbientEmbedding C D) (f : AmbientEmbedding D E) (t : A) :
    (e.comp f).map t = f.map t ∘ e.map t := rfl
end AmbientEmbedding
end Bamler.MetricFlow.Correspondence
