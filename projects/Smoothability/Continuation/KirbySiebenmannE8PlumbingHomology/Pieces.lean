import Continuation.KirbySiebenmannE8PlumbingHomology.Collar
import Continuation.KirbySiebenmannE8PlumbingHomology.Block

/-! The central whole disk and each adjacent collar are closed pieces of the enlarged block. -/
noncomputable section
open Set Metric Topology
namespace Smoothability.EightPlumbing
open Kummer TauCeti

def central (i : Fin 8) : C(DiskBundle, enlargedBlock i) :=
  ⟨fun x => ⟨block i x, (block_mem_enlarged i i x).mpr (Or.inl rfl)⟩,
    (block i).continuous.subtype_mk _⟩

theorem collarWindow_base_mem (i : Fin 8) (z : CollarDisk × UnitDisk) :
    resolutionBase (collarWindow i z).val ∈ collarBase i :=
  ⟨z.1, (resolutionBase_left (z.2.val, baseCoord i z.1.val)).symm⟩

def peripheral {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    C(CollarDisk × UnitDisk, enlargedBlock i) :=
  ⟨fun z => ⟨block j (collarWindow i z), (block_mem_enlarged i j _).mpr (Or.inr ⟨ha,
    collarWindow_base_mem i z⟩)⟩,
    ((block j).continuous.comp (collarWindow i).continuous).subtype_mk _⟩

theorem isClosedEmbedding_central (i : Fin 8) : IsClosedEmbedding (central i) := by
  refine ⟨(isClosedEmbedding_block i).isEmbedding.codRestrict _ _, ?_⟩
  have he : range (central i) =
      (Subtype.val : enlargedBlock i → Plumbing) ⁻¹' range (block i) := by
    ext x
    exact ⟨fun ⟨y, h⟩ => ⟨y, congrArg Subtype.val h⟩, fun ⟨y, h⟩ => ⟨y, Subtype.ext h⟩⟩
  rw [he]
  exact (isClosedEmbedding_block i).isClosed_range.preimage continuous_subtype_val

theorem isClosedEmbedding_peripheral {i j : Fin 8} (ha : e8Plumbing.toSimpleGraph.Adj i j) :
    IsClosedEmbedding (peripheral ha) := by
  refine ⟨((isClosedEmbedding_block j).isEmbedding.comp
    (isOpenEmbedding_collarWindow i).isEmbedding).codRestrict _ _, ?_⟩
  have he : range (peripheral ha) =
      (Subtype.val : enlargedBlock i → Plumbing) ⁻¹' range (block j) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨collarWindow i z, rfl⟩
    · rintro ⟨w, hw⟩
      have hm : block j w ∈ enlargedBlock i := hw.symm ▸ x.property
      have hb := ((block_mem_enlarged i j w).mp hm).resolve_left ha.ne'
      obtain ⟨z, hz⟩ : w ∈ range (collarWindow i) := (collarWindow_range i).symm ▸ hb.2
      exact ⟨z, Subtype.ext ((congrArg (block j) hz).trans hw)⟩
  rw [he]
  exact (isClosedEmbedding_block j).isClosed_range.preimage continuous_subtype_val

theorem enlarged_pieces_cover (i : Fin 8) (x : enlargedBlock i) :
    x ∈ range (central i) ∨
      ∃ j : Fin 8, ∃ ha : e8Plumbing.toSimpleGraph.Adj i j, x ∈ range (peripheral ha) := by
  obtain ⟨⟨k, w⟩, he⟩ := Quotient.mk_surjective x.val
  change block k w = x.val at he
  have hm : block k w ∈ enlargedBlock i := he.symm ▸ x.property
  rcases (block_mem_enlarged i k w).mp hm with h | ⟨ha, hb⟩
  · subst k
    exact Or.inl ⟨w, Subtype.ext he⟩
  · obtain ⟨z, hz⟩ : w ∈ range (collarWindow i) := (collarWindow_range i).symm ▸ hb
    exact Or.inr ⟨k, ha, z, Subtype.ext ((congrArg (block k) hz).trans he)⟩

end Smoothability.EightPlumbing
