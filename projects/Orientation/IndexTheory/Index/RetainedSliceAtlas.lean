import IndexTheory.Index.RetainedPhysicalQuotient
import Mathlib.Tactic

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.RetainedSliceAtlas
open Set Topology PhysicalPhaseTrivialization RetainedPhysicalQuotient
variable {P E : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A finite positive-slice atlas on the literal original quotient image of T.
Its comparison quotient, representatives, relative open embeddings and entire
finite cover all refer to that SAME T and its actual ambient realization. -/
def HasFiniteRetainedAtlas (S : Set (P × E)) (u : E)
    (a : MulAction Circle S) (T : Set S) : Prop :=
  ∃ hV : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ ambientRetained T ↔ x ∈ ambientRetained T,
  let aV := physicalAction (ambientRetained T) u hV
  let Q := UniversalCircleQuotient4.orbitQuotient aV
  let W := @Quotient.mk S (@MulAction.orbitRel Circle S _ a) '' T
  IsCompact W ∧
  ∃ e : Q ≃ₜ W,
    (∀ x : ambientRetained T,
      (e (@Quotient.mk _ (@MulAction.orbitRel Circle _ _ aV) x)).val=
        @Quotient.mk S (@MulAction.orbitRel Circle S _ a) (retainedInclusion T x)) ∧
  ∃ ℓ : Q → E →L[ℂ] ℂ,
  ∃ j : ∀ q, PositiveSlice (ambientRetained T) u (ℓ q) → W,
    (∀ q, IsOpenEmbedding (j q) ∧
      (∀ y, (j q y).val=
        @Quotient.mk S (@MulAction.orbitRel Circle S _ a) (retainedInclusion T y.val)) ∧
      range (j q)=(Subtype.val : W → UniversalCircleQuotient4.orbitQuotient a) ⁻¹'
        (@Quotient.mk S (@MulAction.orbitRel Circle S _ a) ''
          {x : S | x ∈ T ∧ ℓ q (u+x.val.2)≠0}) ∧ e q ∈ range (j q)) ∧
    ∃ t : Finset Q, (univ : Set W) ⊆ ⋃ q ∈ t, range (j q)

/-- Invariance, compactness and physical nonvanishing on the same retained set
produce its actual quotient-image homeomorphism and a finite positive-slice
cover in the relative topology. No quotient comparison or atlas is assumed. -/
theorem exists_finite_retained_atlas (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (a : MulAction Circle S)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (T : Set S) (hT : ∀ (z : Circle) x, @SMul.smul Circle S a.toSMul z x ∈ T ↔ x ∈ T)
    (hcT : IsCompact T) (hn : ∀ x ∈ T, u+x.val.2≠0) :
    HasFiniteRetainedAtlas S u a T := by
  let := a
  let V := ambientRetained T
  let hV := ambientRetained_invariant S u hS a ha T hT
  let aV := physicalAction V u hV
  let := aV
  have hcV : IsCompact V := hcT.image continuous_subtype_val
  let : CompactSpace V := isCompact_iff_compactSpace.mp hcV
  have hnv : ∀ x : V, u+x.val.2≠0 := by
    rintro ⟨x,y,hy,rfl⟩
    exact hn y hy
  obtain ⟨e,he⟩ := exists_retained_quotient_homeomorph S u hS a ha T hT hcT
  have cover := PhysicalSliceQuotientAtlas.slice_patches_cover V u hV aV
    (continuous_actual_action V u aV (fun _ _ => rfl)) (fun _ _ => rfl) hnv
  obtain ⟨ℓ,j,hj,hfinite⟩ := FinitePhysicalSliceCover.finite_actual_slice_cover V u aV cover
  have hrep (q : UniversalCircleQuotient4.orbitQuotient aV)
      (y : PositiveSlice V u (ℓ q)) :
      (e (j q y)).val=Quotient.mk (MulAction.orbitRel Circle S) (retainedInclusion T y.val) := by
    rw [(hj q).2.1]
    exact he y.val
  have hinT (x : V) : retainedInclusion T x ∈ T := by
    have hm : retainedInclusion T x ∈ range (retainedInclusion T) := ⟨x,rfl⟩
    simpa only [range_retainedInclusion] using hm
  refine ⟨hV,hcT.image continuous_quot_mk,e,he,ℓ,(fun q => e ∘ j q),?_,?_⟩
  · intro q
    refine ⟨e.isOpenEmbedding.comp (hj q).1,hrep q,?_,?_⟩
    · ext y
      constructor
      · rintro ⟨v,rfl⟩
        refine ⟨retainedInclusion T v.val,⟨hinT v.val,?_⟩,(hrep q v).symm⟩
        exact CirclePhaseSlice.sliceSet_subset_chartSet _ v.property
      · rintro ⟨x,⟨hx,hd⟩,hqx⟩
        let v : V := ⟨x.val,⟨x,hx,rfl⟩⟩
        have hm : Quotient.mk (MulAction.orbitRel Circle V) v ∈ range (j q) := by
          rw [(hj q).2.2.1]
          exact ⟨v,hd,rfl⟩
        obtain ⟨w,hw⟩ := hm
        refine ⟨w,Subtype.ext ?_⟩
        change (e (j q w)).val=y.val
        rw [hw,he]
        exact hqx
    · obtain ⟨y,hy⟩ := (hj q).2.2.2
      exact ⟨y,congrArg e hy⟩
  · obtain ⟨t,ht⟩ := hfinite univ isCompact_univ
    refine ⟨t,?_⟩
    intro y _
    obtain ⟨q,hq⟩ := mem_iUnion.mp (ht (mem_univ (e.symm y)))
    obtain ⟨hqt,v,hv⟩ := mem_iUnion.mp hq
    refine mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hqt,⟨v,?_⟩⟩⟩
    change e (j q v)=y
    rw [hv,e.apply_symm_apply]

end IndexTheory.Index.RetainedSliceAtlas
#lint- only unusedArguments simpNF synTaut
