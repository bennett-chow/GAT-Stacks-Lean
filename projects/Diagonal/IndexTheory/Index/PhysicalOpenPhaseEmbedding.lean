import IndexTheory.Index.PhysicalOpenPhaseDomain

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.PhysicalOpenPhaseEmbedding
open Set Topology RegularPhaseSlice PhysicalOpenPhaseDomain
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- The literal phase hyperplane domain embeds openly into the actual original
orbit quotient, with exact physical representatives and the entire functional
patch as image. Openness of the ambient subset is needed only for the domain
itself to be open in the hyperplane model. -/
theorem exists_open_embedding (S : Set (P × E)) (u : E)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S ↔ x ∈ S)
    (a : MulAction Circle S) (hc : @ContinuousSMul Circle S a.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S),
      (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (l : E →L[ℂ] ℂ) :
    ∃ j : domain S u l → UniversalCircleQuotient4.orbitQuotient a,
      IsOpenEmbedding j ∧
      (∀ x, j x=@Quotient.mk S (@MulAction.orbitRel Circle S _ a)
        ⟨realization u l x.val,x.property.1⟩) ∧
      range j=@Quotient.mk S (@MulAction.orbitRel Circle S _ a) ''
        {x : S | l (u+x.val.2)≠0} := by
  obtain ⟨j,hj,hr,hi⟩ :=
    PhysicalSliceQuotientAtlas.actual_slice_open_embedding S u hS a hc ha l
  let e := sliceHomeomorph S u l
  refine ⟨j ∘ e,hj.comp e.isOpenEmbedding,fun x => hr (e x),?_⟩
  rw [range_comp,e.surjective.range_eq,image_univ,hi]

end IndexTheory.Index.PhysicalOpenPhaseEmbedding
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhysicalOpenPhaseEmbedding.exists_open_embedding
#print axioms IndexTheory.Index.PhysicalOpenPhaseEmbedding.exists_open_embedding
#lint- only unusedArguments simpNF synTaut
