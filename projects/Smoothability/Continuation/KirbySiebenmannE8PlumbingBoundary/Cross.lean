import Continuation.KirbySiebenmannE8PlumbingHomology.Radial

/-! The two closed coordinate pieces of a whole open enlarged plumbing overlap. -/
noncomputable section
open Set Topology Metric
namespace Smoothability.EightPlumbing

abbrev EdgeSide := CollarDisk × UnitDisk

/-- Both polar coordinates vary in the enlarged disk, and at least one belongs to the
original closed fiber disk. The two radii can both equal one at the seam. -/
def edgeCrossSet : Set (CollarDisk × CollarDisk) :=
  {p | ‖(p.1 : ℂ)‖ ≤ 1 ∨ ‖(p.2 : ℂ)‖ ≤ 1}

abbrev EdgeCross := ↥edgeCrossSet

def edgeCrossLeft : C(EdgeSide, EdgeCross) where
  toFun z := ⟨(z.1, unitToCollar z.2), Or.inr (mem_closedBall_zero_iff.mp z.2.property)⟩
  continuous_toFun := (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _

def edgeCrossSwap : EdgeCross ≃ₜ EdgeCross where
  toFun z := ⟨z.val.swap, z.property.symm⟩
  invFun z := ⟨z.val.swap, z.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _

def edgeCrossRight : C(EdgeSide, EdgeCross) :=
  (ContinuousMap.ofClass edgeCrossSwap).comp edgeCrossLeft

theorem isClosedEmbedding_edgeCrossLeft : IsClosedEmbedding edgeCrossLeft := by
  have hf : IsEmbedding unitToCollar := IsEmbedding.subtypeVal.codRestrict _ _
  have hmem (z : EdgeSide) : Prod.map id unitToCollar z ∈ edgeCrossSet :=
    Or.inr (mem_closedBall_zero_iff.mp z.2.property)
  refine ⟨?_, ?_⟩
  · change IsEmbedding (codRestrict (Prod.map id unitToCollar) edgeCrossSet hmem)
    exact ((IsEmbedding.id (X := CollarDisk)).prodMap hf).codRestrict _ _
  · have he : range edgeCrossLeft = {x : EdgeCross | ‖(x.val.2 : ℂ)‖ ≤ 1} := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact mem_closedBall_zero_iff.mp w.2.property
      · intro h
        exact ⟨(x.val.1, ⟨x.val.2.val, mem_closedBall_zero_iff.mpr h⟩), rfl⟩
    rw [he]
    exact isClosed_le ((continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)).norm) continuous_const

theorem isClosedEmbedding_edgeCrossRight : IsClosedEmbedding edgeCrossRight :=
  edgeCrossSwap.isClosedEmbedding.comp isClosedEmbedding_edgeCrossLeft

theorem edgeCross_cover (x : EdgeCross) : x ∈ range edgeCrossLeft ∨ x ∈ range edgeCrossRight := by
  rcases x.property with h | h
  · exact Or.inr ⟨(x.val.2, ⟨x.val.1.val, mem_closedBall_zero_iff.mpr h⟩), rfl⟩
  · exact Or.inl ⟨(x.val.1, ⟨x.val.2.val, mem_closedBall_zero_iff.mpr h⟩), rfl⟩

/-- The actual quotient presentation of a space by two embedded closed coordinate pieces. -/
def twoSideMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (l r : C(A, B)) :
    C(A ⊕ A, B) :=
  ⟨Sum.elim l r, continuous_sum_dom.mpr ⟨l.continuous, r.continuous⟩⟩

theorem isQuotientMap_twoSideMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (l r : C(A, B)) (hl : IsClosedEmbedding l) (hr : IsClosedEmbedding r)
    (hcov : ∀ x, x ∈ range l ∨ x ∈ range r) : IsQuotientMap (twoSideMap l r) := by
  have hs : Function.Surjective (twoSideMap l r) := by
    intro x
    rcases hcov x with ⟨y, hy⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl y, hy⟩
    · exact ⟨Sum.inr y, hy⟩
  have hc : IsClosedMap (twoSideMap l r) := by
    intro s h
    have he : twoSideMap l r '' s = l '' (Sum.inl ⁻¹' s) ∪ r '' (Sum.inr ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases y with y | y
        · exact Or.inl ⟨y, hy, rfl⟩
        · exact Or.inr ⟨y, hy, rfl⟩
      · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨Sum.inl y, hy, rfl⟩
        · exact ⟨Sum.inr y, hy, rfl⟩
    rw [he]
    exact (hl.isClosedMap _ (h.preimage continuous_inl)).union
      (hr.isClosedMap _ (h.preimage continuous_inr))
  exact hc.isQuotientMap (twoSideMap l r).continuous hs

end Smoothability.EightPlumbing
