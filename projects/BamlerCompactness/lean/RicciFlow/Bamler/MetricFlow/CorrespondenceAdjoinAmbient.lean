/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAdjoin
import RicciFlow.Bamler.MetricFlow.ComparisonAmbient
/-! # Canonical ambient embedding after adjoining an actual flow -/
open Set MeasureTheory
open scoped ENNReal
namespace Bamler.MetricFlow.Correspondence
universe u v v' w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A L : Set ℝ}
  {C : Correspondence.{u, v} F A} {D : Correspondence.{u, v'} F A}
/-- Extend an actual ambient embedding after adjoining the SAME new flow.
The new slice maps are its original embeddings followed by the given ambient
maps; every old commuting law and the new commuting law hold exactly. Source
and target ambient universes may differ. -/
def AmbientEmbedding.adjoinFlow (a : C.AmbientEmbedding D) (hLA : L ⊆ A)
    (G : MetricFlow.{u} L) (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩)
    (he : ∀ t, Isometry (e t)) :
    AmbientEmbedding (C.adjoinFlow hLA G e he)
      (D.adjoinFlow hLA G (fun t x => a.map ⟨t, hLA t.property⟩ (e t x))
        (fun t => (a.isometry_map _).comp (he t))) where
  times_subset o := by
    cases o with | none => exact subset_rfl | some i => exact a.times_subset i
  map := a.map
  isometry_map := a.isometry_map
  map_embedding o := by
    cases o with | none => exact fun _ _ => rfl | some i => exact a.map_embedding i
end Bamler.MetricFlow.Correspondence
