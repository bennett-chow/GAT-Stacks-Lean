import IndexTheory.Index.InvariantQuotientEmbedding
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.InvariantOpenQuotientEmbedding
open Set Topology

/-- An actual equivariant open embedding gives an open embedding of the genuine
orbit quotients. No compactness is required, so this applies to local phase patches. -/
theorem exists_open_quotient_embedding {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Circle X] [MulAction Circle Y]
    [ContinuousConstSMul Circle Y]
    (i : X → Y) (hi : IsOpenEmbedding i)
    (heq : ∀ (z : Circle) x, i (z • x)=z • i x) :
    ∃ j : Quotient (MulAction.orbitRel Circle X) →
      Quotient (MulAction.orbitRel Circle Y),
      IsOpenEmbedding j ∧
      (∀ x, j (Quotient.mk (MulAction.orbitRel Circle X) x)=
        Quotient.mk (MulAction.orbitRel Circle Y) (i x)) ∧
      Set.range j=Quotient.mk (MulAction.orbitRel Circle Y) '' Set.range i := by
  have hrel : ∀ x y, MulAction.orbitRel Circle X x y →
      MulAction.orbitRel Circle Y (i x) (i y) := by
    rintro x y ⟨z,hz⟩
    exact ⟨z,(heq z y).symm.trans (congrArg i hz)⟩
  let j := Quotient.map i hrel
  have hj (x : X) : j (Quotient.mk (MulAction.orbitRel Circle X) x)=
      Quotient.mk (MulAction.orbitRel Circle Y) (i x) := rfl
  have hcont : Continuous j := continuous_quot_lift _ (continuous_quot_mk.comp hi.continuous)
  have hinjQ : Function.Injective j := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y h
    change Quotient.mk _ (i x)=Quotient.mk _ (i y) at h
    obtain ⟨z,hz⟩ := Quotient.exact h
    apply Quotient.sound
    exact ⟨z,hi.injective ((heq z y).trans hz)⟩
  have hopen : IsOpenMap j := by
    intro S hS
    have him : j '' S=Quotient.mk (MulAction.orbitRel Circle Y) ''
        (i '' (Quotient.mk (MulAction.orbitRel Circle X) ⁻¹' S)) := by
      ext q
      constructor
      · rintro ⟨x,hx,rfl⟩
        induction x using Quotient.inductionOn with
        | h x => exact ⟨i x,⟨x,hx,rfl⟩,rfl⟩
      · rintro ⟨y,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨Quotient.mk _ x,hx,rfl⟩
    rw [him]
    exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _
      (hi.isOpenMap _ (hS.preimage continuous_quot_mk))
  refine ⟨j,IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinjQ hopen,hj,?_⟩
  ext q
  constructor
  · rintro ⟨x,rfl⟩
    induction x using Quotient.inductionOn with
    | h x => exact ⟨i x,⟨x,rfl⟩,rfl⟩
  · rintro ⟨y,⟨x,rfl⟩,rfl⟩
    exact ⟨Quotient.mk _ x,rfl⟩

/-- Every actual invariant open patch embeds openly in the full orbit quotient,
with EXACT representative formula and range. -/
theorem invariant_open_patch {X : Type*} [TopologicalSpace X]
    [MulAction Circle X] [ContinuousConstSMul Circle X]
    (S : Set X) (hopen : IsOpen S)
    (hS : ∀ (z : Circle) x, z • x ∈ S ↔ x ∈ S) :
    letI a := CompactCircleSolutionQuotient.invariantSetAction S
      (fun z x => z • x) (one_smul Circle) mul_smul hS
    ∃ j : UniversalCircleQuotient4.orbitQuotient a → Quotient (MulAction.orbitRel Circle X),
      IsOpenEmbedding j ∧
      (∀ x : S, j (Quotient.mk (MulAction.orbitRel Circle S) x)=
        Quotient.mk (MulAction.orbitRel Circle X) x.val) ∧
      Set.range j=Quotient.mk (MulAction.orbitRel Circle X) '' S := by
  let a := CompactCircleSolutionQuotient.invariantSetAction S
    (fun z x => z • x) (one_smul Circle) mul_smul hS
  simpa only [Subtype.range_val] using
    exists_open_quotient_embedding (Subtype.val : S → X) hopen.isOpenEmbedding_subtypeVal
      (fun _ _ => rfl)
end IndexTheory.Index.InvariantOpenQuotientEmbedding
#lint- only unusedArguments simpNF synTaut
