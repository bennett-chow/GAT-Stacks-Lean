import IndexTheory.Index.PhysicalSliceQuotientAtlas
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.FinitePhysicalSliceCover
open Set Topology PhysicalPhaseTrivialization
variable {P E : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A genuine full physical-slice atlas gives finite actual slice covers of
all compact subsets. The chosen maps retain their exact orbit representatives
and functional-nonzero images; no compactness of the full moduli space is assumed. -/
theorem finite_actual_slice_cover
    (S : Set (P × E)) (u : E) (a : MulAction Circle S)
    (hcover : ∀ q : UniversalCircleQuotient4.orbitQuotient a,
      ∃ ℓ : E →L[ℂ] ℂ,
      ∃ j : PositiveSlice S u ℓ → UniversalCircleQuotient4.orbitQuotient a,
        IsOpenEmbedding j ∧
        (∀ y, j y=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) y.val) ∧
        range j=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) ''
          {x : S | ℓ (u+x.val.2)≠0} ∧ q ∈ range j) :
    ∃ ℓ : UniversalCircleQuotient4.orbitQuotient a → E →L[ℂ] ℂ,
    ∃ j : ∀ q, PositiveSlice S u (ℓ q) → UniversalCircleQuotient4.orbitQuotient a,
      (∀ q, IsOpenEmbedding (j q) ∧
        (∀ y, j q y=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) y.val) ∧
        range (j q)=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) ''
          {x : S | ℓ q (u+x.val.2)≠0} ∧ q ∈ range (j q)) ∧
      ∀ K : Set (UniversalCircleQuotient4.orbitQuotient a), IsCompact K →
        ∃ t : Finset (UniversalCircleQuotient4.orbitQuotient a),
          K ⊆ ⋃ q ∈ t, range (j q) := by
  classical
  choose ℓ j hj hrep hrange hmem using hcover
  refine ⟨ℓ,j,fun q => ⟨hj q,hrep q,hrange q,hmem q⟩,?_⟩
  intro K hK
  exact hK.elim_finite_subcover (fun q => range (j q))
    (fun q => (hj q).isOpen_range) (fun q _ => mem_iUnion.mpr ⟨q,hmem q⟩)
end IndexTheory.Index.FinitePhysicalSliceCover
#lint- only unusedArguments simpNF synTaut
