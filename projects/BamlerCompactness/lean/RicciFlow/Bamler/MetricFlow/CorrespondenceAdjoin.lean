/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Correspondence
/-! # Adjoining an actual flow in the unchanged original ambient slices -/
open Set
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A L : Set ℝ}

/-- Adjoin an actual source-universe metric flow via prescribed isometric maps
into the SAME original ambient slices. The old flows, domains and embeddings
are retained exactly, and the new embedding domain is its entire actual domain. -/
def adjoinFlow (C : Correspondence.{u, v} F A) (hLA : L ⊆ A)
    (G : MetricFlow.{u} L) (e : ∀ t : L, G.Slice t → C.Space ⟨t, hLA t.property⟩)
    (he : ∀ t, Isometry (e t)) :
    Correspondence.{u, v} (I := fun o : Option ι => o.elim L I)
      (fun o : Option ι => match o with | none => G | some i => F i) A where
  Space := C.Space
  metric := C.metric
  times o := match o with | none => L | some i => C.times i
  subset_domain o := by
    cases o with
    | none => exact subset_rfl
    | some i => exact C.subset_domain i
  subset_ambient o := by
    cases o with
    | none => exact hLA
    | some i => exact C.subset_ambient i
  embedding o := by
    cases o with
    | none => exact e
    | some i => exact C.embedding i
  isometry_embedding o := by
    cases o with
    | none => exact he
    | some i => exact C.isometry_embedding i

/-- Reindexing the enlarged correspondence to its old indices recovers the
ENTIRE original correspondence, including all original domains and embeddings. -/
theorem adjoinFlow_reindex_some (C : Correspondence.{u, v} F A) (hLA : L ⊆ A)
    (G : MetricFlow.{u} L) (e : ∀ t : L, G.Slice t → C.Space ⟨t, hLA t.property⟩)
    (he : ∀ t, Isometry (e t)) : (C.adjoinFlow hLA G e he).reindex Option.some = C := rfl

/-- The new flow is embedded at exactly its entire prescribed actual time domain. -/
theorem adjoinFlow_times_none (C : Correspondence.{u, v} F A) (hLA : L ⊆ A)
    (G : MetricFlow.{u} L) (e : ∀ t : L, G.Slice t → C.Space ⟨t, hLA t.property⟩)
    (he : ∀ t, Isometry (e t)) : (C.adjoinFlow hLA G e he).times none = L := rfl

/-- Every new slice map is exactly the prescribed embedding into the original ambient. -/
theorem adjoinFlow_embedding_none (C : Correspondence.{u, v} F A) (hLA : L ⊆ A)
    (G : MetricFlow.{u} L) (e : ∀ t : L, G.Slice t → C.Space ⟨t, hLA t.property⟩)
    (he : ∀ t, Isometry (e t)) (t : L) :
    (C.adjoinFlow hLA G e he).embedding none t = e t := rfl
end Bamler.MetricFlow.Correspondence
