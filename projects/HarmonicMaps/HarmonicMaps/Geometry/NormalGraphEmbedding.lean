/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # The actual normal graph and its supplied chart are embeddings

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

open Set Topology
noncomputable section

namespace Submodule

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M]

/-- A continuous normal graph is embedded on its actual parameter subset. -/
theorem isEmbedding_normalGraph_restrict
    (P : Submodule ℝ E) [CompleteSpace P] (c : E)
    {u : P → Pᗮ} {U : Set P} (hu : ContinuousOn u U) :
    IsEmbedding (fun x : U => c + (x : E) + (u x : E)) := by
  let R : U → E := fun x => c + (x : E) + (u x : E)
  let pi : E → P := fun z => P.orthogonalProjectionOnto (z - c)
  have hR : Continuous R :=
    (continuous_const.add (P.subtypeL.continuous.comp continuous_subtype_val)).add
      (Pᗮ.subtypeL.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hu))
  have hpi : Continuous pi :=
    P.orthogonalProjectionOnto.continuous.comp (continuous_id.sub continuous_const)
  have hleft : pi ∘ R = (Subtype.val : U → P) := by
    funext x
    have hd : c + (x : E) + (u x : E) - c = (x : E) + (u x : E) := by abel
    dsimp only [pi, R, Function.comp_apply]
    rw [hd, map_add, P.orthogonalProjectionOnto_mem_subspace_eq_self,
      P.orthogonalProjectionOnto_apply_of_mem_orthogonal (u x).property, add_zero]
  exact IsEmbedding.of_comp hR hpi (hleft.symm ▸ IsEmbedding.subtypeVal)

/-- The image of this same graph in a supplied chart is an embedded physical
branch. Only actual source containment and continuity of the graph are needed. -/
theorem isEmbedding_chart_normalGraph_restrict
    (P : Submodule ℝ E) [CompleteSpace P] (c : E)
    (Fb : OpenPartialHomeomorph E M) {u : P → Pᗮ} {U : Set P}
    (hu : ContinuousOn u U)
    (hsource : ∀ x ∈ U, c + (x : E) + (u x : E) ∈ Fb.source) :
    IsEmbedding (fun x : U => Fb (c + (x : E) + (u x : E))) := by
  have hgraph := P.isEmbedding_normalGraph_restrict c hu
  have hlift := hgraph.codRestrict Fb.source (fun x : U => hsource x x.property)
  exact Fb.isOpenEmbedding_restrict.isEmbedding.comp hlift

end Submodule

end
