import IndexTheory.Index.PhysicalPhaseTrivialization
import IndexTheory.Index.PhysicalPhaseQuotientPatch
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalSliceQuotientAtlas
open Set Topology
open PhysicalPhaseTrivialization
variable {P E : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The actual positive phase slice is an open coordinate patch in the original
orbit quotient, with exact representatives and range. This constructs a local
topological atlas; finite-dimensional smooth charts require the regular equation. -/
theorem actual_slice_open_embedding (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (a : MulAction Circle S) (hc : @ContinuousSMul Circle S a.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (ℓ : E →L[ℂ] ℂ) :
    ∃ j : PositiveSlice S u ℓ → UniversalCircleQuotient4.orbitQuotient a,
      IsOpenEmbedding j ∧
      (∀ y, j y=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) y.val) ∧
      range j=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) ''
        {x : S | ℓ (u+x.val.2)≠0} := by
  let := a
  let := hc
  obtain ⟨hs,j,hj,hrep,hrange⟩ :=
    PhysicalPhaseQuotientPatch.actual_phase_patch S u a hc ha ℓ
  let aP : MulAction Circle (Patch S u ℓ) := CompactCircleSolutionQuotient.invariantSetAction {x : S | ℓ (u+x.val.2)≠0}
    (fun z x => z • x) (one_smul Circle) mul_smul hs
  let e := phaseHomeomorph S u ℓ hS
  have he : ∀ (z : Circle) (x : Patch S u ℓ),
      (@SMul.smul Circle _ aP.toSMul z x).val.val=UniversalCircle4.shiftCircle u z x.val.val :=
    fun z x => ha z x.val
  let : MulAction Circle (Patch S u ℓ) := aP
  let q := EquivariantProductQuotient.quotientSliceHomeomorph e
    (phaseHomeomorph_equivariant S u ℓ hS aP he)
  refine ⟨j ∘ q.symm,hj.comp q.symm.isOpenEmbedding,?_,?_⟩
  · intro y
    change j (Quotient.mk _ (e.symm (1,y)))=Quotient.mk _ y.val
    rw [hrep]
    congr 1
    apply Subtype.ext
    change (e.symm (1,y)).val.val=y.val.val
    rw [phaseHomeomorph_symm]
    simp [UniversalCircle4.shiftCircle]
  · rw [range_comp,q.symm.surjective.range_eq,image_univ,hrange]

/-- At every nonzero physical spinor a genuine bounded complex functional detects it.
Consequently the actual open slice patches cover the entire original quotient. -/
theorem slice_patches_cover
    (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (a : MulAction Circle S) (hc : @ContinuousSMul Circle S a.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (hn : ∀ x : S, u+x.val.2≠0) :
    ∀ q : UniversalCircleQuotient4.orbitQuotient a,
      ∃ ℓ : E →L[ℂ] ℂ,
      ∃ j : PositiveSlice S u ℓ → UniversalCircleQuotient4.orbitQuotient a,
        IsOpenEmbedding j ∧
        (∀ y, j y=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) y.val) ∧
        range j=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) ''
          {x : S | ℓ (u+x.val.2)≠0} ∧ q ∈ range j := by
  let := a
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨ℓ,_,hℓ⟩ := exists_dual_vector ℂ (u+x.val.2) (norm_ne_zero_iff.mpr (hn x))
    have hdet : ℓ (u+x.val.2)≠0 := by
      rw [hℓ]
      exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x))
    obtain ⟨j,hj,hrep,hrange⟩ := actual_slice_open_embedding S u hS a hc ha ℓ
    refine ⟨ℓ,j,hj,hrep,hrange,?_⟩
    rw [hrange]
    exact ⟨x,hdet,rfl⟩
end IndexTheory.Index.PhysicalSliceQuotientAtlas
#lint- only unusedArguments simpNF synTaut
