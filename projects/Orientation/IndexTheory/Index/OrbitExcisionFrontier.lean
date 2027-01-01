import IndexTheory.Index.InvariantQuotientEmbedding
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitExcisionFrontier
open Set Topology
variable {X : Type*} [TopologicalSpace X] [MulAction Circle X]

omit [TopologicalSpace X] in
/-- The inverse image of the projected actual invariant set is exactly that set. -/
theorem preimage_image_invariant (S : Set X)
    (hS : ∀ (z : Circle) x, z • x ∈ S ↔ x ∈ S) :
    Quotient.mk (MulAction.orbitRel Circle X) ⁻¹'
      (Quotient.mk (MulAction.orbitRel Circle X) '' S)=S := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨z,hz⟩ := Quotient.exact he
    apply (hS z x).mp
    change z • x=y at hz
    rw [hz]
    exact hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- The actual open quotient projection carries the ENTIRE frontier of an
invariant subset to the entire frontier of its image. -/
theorem image_frontier_invariant [ContinuousConstSMul Circle X]
    (S : Set X) (hS : ∀ (z : Circle) x, z • x ∈ S ↔ x ∈ S) :
    Quotient.mk (MulAction.orbitRel Circle X) '' frontier S=
      frontier (Quotient.mk (MulAction.orbitRel Circle X) '' S) := by
  have h := MulAction.isOpenQuotientMap_quotientMk.isOpenMap.preimage_frontier_eq_frontier_preimage
    (continuous_quot_mk : Continuous (Quotient.mk (MulAction.orbitRel Circle X)))
    (Quotient.mk (MulAction.orbitRel Circle X) '' S)
  rw [preimage_image_invariant S hS] at h
  rw [← h]
  exact Set.image_preimage_eq _ Quotient.mk_surjective

omit [TopologicalSpace X] in
/-- Projection commutes with deleting a full invariant open neighborhood. -/
theorem image_complement_invariant (S : Set X)
    (hS : ∀ (z : Circle) x, z • x ∈ S ↔ x ∈ S) :
    Quotient.mk (MulAction.orbitRel Circle X) '' Sᶜ=
      (Quotient.mk (MulAction.orbitRel Circle X) '' S)ᶜ := by
  apply Set.preimage_injective.mpr Quotient.mk_surjective
  rw [preimage_image_invariant Sᶜ (fun z x => not_congr (hS z x)),
    preimage_compl,preimage_image_invariant S hS]

/-- A compact full solution space and invariant open deletion produce a compact
retained subset in the actual quotient. Its entire topological frontier is the
projected original frontier, not a separately supplied boundary model. -/
theorem compact_excision_frontier [ContinuousConstSMul Circle X] [CompactSpace X]
    (S : Set X) (hS : ∀ (z : Circle) x, z • x ∈ S ↔ x ∈ S)
    (hopen : IsOpen S) :
    IsCompact (Quotient.mk (MulAction.orbitRel Circle X) '' Sᶜ) ∧
    frontier (Quotient.mk (MulAction.orbitRel Circle X) '' Sᶜ)=
      Quotient.mk (MulAction.orbitRel Circle X) '' frontier S := by
  refine ⟨hopen.isClosed_compl.isCompact.image continuous_quot_mk,?_⟩
  rw [image_complement_invariant S hS,frontier_compl,image_frontier_invariant S hS]

/-- The full upstairs frontier is invariant under the same original action. -/
theorem frontier_invariant [ContinuousConstSMul Circle X]
    (S : Set X) (hS : ∀ (z : Circle) x, z • x ∈ S ↔ x ∈ S) :
    ∀ (z : Circle) x, z • x ∈ frontier S ↔ x ∈ frontier S := by
  have hp := MulAction.isOpenQuotientMap_quotientMk.isOpenMap.preimage_frontier_eq_frontier_preimage
    (continuous_quot_mk : Continuous (Quotient.mk (MulAction.orbitRel Circle X)))
    (Quotient.mk (MulAction.orbitRel Circle X) '' S)
  rw [preimage_image_invariant S hS] at hp
  intro z x
  rw [← hp]
  change Quotient.mk (MulAction.orbitRel Circle X) (z • x) ∈
    frontier (Quotient.mk (MulAction.orbitRel Circle X) '' S) ↔
      Quotient.mk (MulAction.orbitRel Circle X) x ∈
        frontier (Quotient.mk (MulAction.orbitRel Circle X) '' S)
  have he : Quotient.mk (MulAction.orbitRel Circle X) (z • x)=
      Quotient.mk (MulAction.orbitRel Circle X) x := Quotient.sound ⟨z,rfl⟩
  rw [he]

/-- The actual quotient of the complete upstairs frontier is homeomorphic to
the complete frontier in the global quotient. Compactness and Hausdorffness
justify the topology; equality is not merely a bijection of orbit sets. -/
theorem exists_frontier_quotient_homeomorph [ContinuousConstSMul Circle X]
    [T2Space (Quotient (MulAction.orbitRel Circle X))]
    (S : Set X) (hS : ∀ (z : Circle) x, z • x ∈ S ↔ x ∈ S)
    (hc : IsCompact (frontier S)) :
    letI a := CompactCircleSolutionQuotient.invariantSetAction (frontier S)
      (fun z x => z • x) (one_smul Circle) mul_smul (frontier_invariant S hS)
    Nonempty (UniversalCircleQuotient4.orbitQuotient a ≃ₜ
      frontier (Quotient.mk (MulAction.orbitRel Circle X) '' S)) := by
  let a := CompactCircleSolutionQuotient.invariantSetAction (frontier S)
    (fun z x => z • x) (one_smul Circle) mul_smul (frontier_invariant S hS)
  let : CompactSpace (frontier S) := isCompact_iff_compactSpace.mp hc
  obtain ⟨j,hj,_,hrange⟩ := InvariantQuotientEmbedding.exists_closed_quotient_embedding
    (Subtype.val : frontier S → X) continuous_subtype_val Subtype.val_injective
    (fun _ _ => rfl)
  have hr : Set.range j=frontier (Quotient.mk (MulAction.orbitRel Circle X) '' S) := by
    rw [hrange,Subtype.range_val,image_frontier_invariant S hS]
  exact ⟨hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩
end IndexTheory.Index.OrbitExcisionFrontier
#lint- only unusedArguments simpNF synTaut
