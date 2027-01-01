import Continuation.KirbySiebenmannE8PlumbingBoundary.Faces
import Continuation.KirbySiebenmannE8PlumbingHomology.Overlap

/-! Away from all other compact blocks, the exposed face is the actual single-block fiber sphere. -/
noncomputable section
open Set Topology Metric TopologicalSpace
namespace Smoothability.EightPlumbing
open Kummer TauCeti

/-- The open locus belonging exclusively to the prescribed compact vertex block. -/
def singleBlockSite (i : Fin 8) : Opens Plumbing :=
  ⟨⋂ k : {k : Fin 8 // k ≠ i}, (range (block k.val))ᶜ,
    isOpen_iInter_of_finite fun k => (isClosedEmbedding_block k.val).isClosed_range.isOpen_compl⟩

theorem mem_singleBlockSite (i : Fin 8) (p : Plumbing) :
    p ∈ singleBlockSite i ↔ ∀ k, k ≠ i → p ∉ range (block k) := by
  exact ⟨fun h k hk => mem_iInter.mp h ⟨k, hk⟩,
    fun h => mem_iInter.mpr fun k => h k.val k.property⟩

private theorem singleBlockSite_subset (i : Fin 8) :
    (singleBlockSite i : Set Plumbing) ⊆ range (block i) := by
  intro p hp
  obtain ⟨⟨k, w⟩, he⟩ := Quotient.mk_surjective p
  change block k w = p at he
  by_cases h : k = i
  · subst k
    exact ⟨w, he⟩
  · exact ((mem_singleBlockSite i p).mp hp k h ⟨w, he⟩).elim

def singleBlockPreimage (i : Fin 8) : Opens DiskBundle :=
  ⟨block i ⁻¹' (singleBlockSite i : Set Plumbing), (singleBlockSite i).isOpen.preimage
    (block i).continuous⟩

/-- The open locus with one physical block has its true original subspace topology. -/
def singleBlockHomeomorph (i : Fin 8) : singleBlockPreimage i ≃ₜ singleBlockSite i :=
  (isClosedEmbedding_block i).isEmbedding.homeomorphOfSubsetRange (singleBlockSite_subset i)

theorem singleBlock_exposed_iff (i : Fin 8) (v : singleBlockPreimage i) :
    block i v.val ∈ exposedFaces ↔ ‖(resolutionMap v.val.val).val‖ = 1 := by
  rw [block_mem_exposedFaces]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  rintro j a ⟨u, hu⟩
  let t : UnitDisk := ⟨u.val, ball_subset_closedBall u.property⟩
  obtain ⟨w, hw⟩ := exists_window_of_base (x := v.val) (i := j) (u := t) hu.symm
  exact (mem_singleBlockSite i _).mp v.property j a.ne'
    ⟨window i (w, t), ((block_eq_iff a.ne _ _).mpr ⟨a, (t, w), hw, rfl⟩).symm⟩

/-- The true single-block opens and the actual edge overlaps cover the whole compact plumbing. -/
theorem singleBlock_or_edge (p : Plumbing) : (∃ i, p ∈ singleBlockSite i) ∨
    ∃ i j, e8Plumbing.toSimpleGraph.Adj i j ∧ p ∈ enlargedBlock i ∧ p ∈ enlargedBlock j := by
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.mk_surjective p
  by_cases h : ∃ j, j ≠ i ∧ block i x ∈ range (block j)
  · obtain ⟨j, hji, y, hy⟩ := h
    have ha := ((block_eq_iff hji.symm x y).mp hy.symm).1
    have hm : block i x ∈ enlargedBlock j := hy ▸ (central j y).property
    exact Or.inr ⟨i, j, ha, (central i x).property, hm⟩
  · exact Or.inl ⟨i, (mem_singleBlockSite i _).mpr (fun j hji hm => h ⟨j, hji, hm⟩)⟩

end Smoothability.EightPlumbing
