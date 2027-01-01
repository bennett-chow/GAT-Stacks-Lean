import Continuation.KirbySiebenmannE8PlumbingBoundary.Cross
import Continuation.KirbySiebenmannE8PlumbingHomology.Overlap

/-! The actual two neighboring closed block pieces exhaust their open overlap. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

def overlapSwap (i j : Fin 8) : Overlap i j ≃ₜ Overlap j i where
  toFun x := ⟨x.val, x.property.2, x.property.1⟩
  invFun x := ⟨x.val, x.property.2, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def edgeLeft {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :
    C(EdgeSide, Overlap i j) where
  toFun z := ⟨block i (collarWindow j z), (central i (collarWindow j z)).property,
    (block_mem_enlarged j i _).mpr (Or.inr ⟨a.symm, collarWindow_base_mem j z⟩)⟩
  continuous_toFun := ((block i).continuous.comp (collarWindow j).continuous).subtype_mk _

def edgeRight {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :
    C(EdgeSide, Overlap i j) := (ContinuousMap.ofClass (overlapSwap j i)).comp (edgeLeft a.symm)

theorem range_edgeLeft {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :
    range (edgeLeft a) = (Subtype.val : Overlap i j → Plumbing) ⁻¹' range (block i) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨collarWindow j z, rfl⟩
  · rintro ⟨w, hw⟩
    have hm : block i w ∈ enlargedBlock j := hw.symm ▸ x.property.2
    have hb := ((block_mem_enlarged j i w).mp hm).resolve_left a.ne
    obtain ⟨z, hz⟩ : w ∈ range (collarWindow j) := (collarWindow_range j).symm ▸ hb.2
    exact ⟨z, Subtype.ext ((congrArg (block i) hz).trans hw)⟩

theorem isClosedEmbedding_edgeLeft {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :
    IsClosedEmbedding (edgeLeft a) := by
  refine ⟨?_, ?_⟩
  · let U : Set Plumbing := (enlargedBlock i ⊓ enlargedBlock j : TopologicalSpace.Opens Plumbing)
    have h (z : EdgeSide) : ((block i) ∘ (collarWindow j)) z ∈ U := (edgeLeft a z).property
    change IsEmbedding (codRestrict ((block i) ∘ (collarWindow j)) U h)
    exact ((isClosedEmbedding_block i).isEmbedding.comp
      (isOpenEmbedding_collarWindow j).isEmbedding).codRestrict _ _
  · rw [range_edgeLeft]
    exact (isClosedEmbedding_block i).isClosed_range.preimage continuous_subtype_val

theorem isClosedEmbedding_edgeRight {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) :
    IsClosedEmbedding (edgeRight a) :=
  (overlapSwap j i).isClosedEmbedding.comp (isClosedEmbedding_edgeLeft a.symm)

theorem edgeSide_cover {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j) (x : Overlap i j) :
    x ∈ range (edgeLeft a) ∨ x ∈ range (edgeRight a) := by
  obtain ⟨⟨k, w⟩, he⟩ := Quotient.mk_surjective x.val
  change block k w = x.val at he
  have hl : block k w ∈ enlargedBlock i := he.symm ▸ x.property.1
  have hr : block k w ∈ enlargedBlock j := he.symm ▸ x.property.2
  rcases (block_mem_enlarged i k w).mp hl with rfl | ⟨_, h₁⟩
  · exact Or.inl ((range_edgeLeft a).symm ▸ ⟨w, he⟩)
  · rcases (block_mem_enlarged j k w).mp hr with rfl | ⟨_, h₂⟩
    · have hz : (overlapSwap i k) x ∈ range (edgeLeft a.symm) :=
        (range_edgeLeft a.symm).symm ▸ ⟨w, he⟩
      obtain ⟨z, hz⟩ := hz
      exact Or.inr ⟨z, congrArg (overlapSwap k i) hz⟩
    · exact (a.ne (collarBase_index h₁ h₂)).elim

/-- On the two genuine block pieces, precisely the points related by the literal
base/fiber swap have equal images. This includes the full common boundary torus. -/
theorem edgeLeft_eq_edgeRight_iff {i j : Fin 8} (a : e8Plumbing.toSimpleGraph.Adj i j)
    (z w : EdgeSide) : edgeLeft a z = edgeRight a w ↔ edgeCrossLeft z = edgeCrossRight w := by
  constructor
  · intro h
    obtain ⟨_, t, ht, hs⟩ := (block_eq_iff a.ne _ _).mp (congrArg Subtype.val h)
    have h₁ := (isOpenEmbedding_collarWindow j).injective
      (ht.trans (collarWindow_unit j t.1 t.2).symm)
    have h₂ := (isOpenEmbedding_collarWindow i).injective
      (hs.trans (collarWindow_unit i t.2 t.1).symm)
    rw [h₁, h₂]
    rfl
  · intro h
    have h₁ : z.1 = unitToCollar w.2 := congrArg (fun p : EdgeCross => p.val.1) h
    have h₂ : w.1 = unitToCollar z.2 := (congrArg (fun p : EdgeCross => p.val.2) h).symm
    apply Subtype.ext
    apply (block_eq_iff a.ne _ _).mpr
    refine ⟨a, (w.2, z.2), ?_, ?_⟩
    · have he : z = (unitToCollar w.2, z.2) := Prod.ext h₁ rfl
      exact (congrArg (collarWindow j) he).trans (collarWindow_unit j w.2 z.2)
    · have he : w = (unitToCollar z.2, w.2) := Prod.ext h₂ rfl
      exact (congrArg (collarWindow i) he).trans (collarWindow_unit i z.2 w.2)

end Smoothability.EightPlumbing
