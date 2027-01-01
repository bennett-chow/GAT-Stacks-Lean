import IndexTheory.Index.RetainedPhysicalQuotient
import IndexTheory.Index.RecenterSolutionQuotient
import IndexTheory.Index.RetainedRadiusLocalization
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.RecenteredRetainedQuotient
open Set Topology
open RecenterSolutionQuotient ReducibleEquationRecenter OriginalProductCircleAction
open RetainedPhysicalQuotient
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The genuine translation of a retained recentered zero into the original
solution fiber. No replacement ambient carrier or quotient topology is used. -/
def retainedRecenter (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (S : Set (P × E)) (hS : S ⊆ {x | equation G f1 p u η x=0})
    (x : S) : {x : P × E // G x=0 ∧ f1 x=η} :=
  solutionHomeomorph G f1 p u η ⟨x.val,hS x.property⟩

omit [NormedSpace ℝ P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [NormedSpace ℝ Z] in
/-- The retained quotient is exactly the literal image of that SAME retained
set in the original solution quotient. The chart transport is obtained from a
closed embedding, proved from actual compactness and the physical Circle action. -/
theorem exists_original_image_homeomorph
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (S : Set (P × E)) (hS : S ⊆ {x | equation G f1 p u η x=0})
    (hact : ∀ z x, UniversalCircle4.shiftCircle (0:E) z x ∈ S ↔ x ∈ S)
    (hcS : IsCompact S) :
    let a0 := physicalAction S (0:E) hact
    let a1 := originalSolutionAction G f1 u η hs
    let T := solutionHomeomorph G f1 p u η ''
      {x : {x : P × E // equation G f1 p u η x=0} | x.val ∈ S}
    ∃ e : UniversalCircleQuotient4.orbitQuotient a0 ≃ₜ
      (@Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1) '' T),
      ∀ x : S,
        (e (@Quotient.mk S (@MulAction.orbitRel Circle S _ a0) x)).val=
          @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1)
            (retainedRecenter G f1 p u η S hS x) := by
  let a0 := physicalAction S (0:E) hact
  let a1 := originalSolutionAction G f1 u η hs
  let := a1
  let : ContinuousSMul Circle {x : P × E // G x=0 ∧ f1 x=η} :=
    continuous_actual_action {x : P × E | G x=0 ∧ f1 x=η} u a1 (fun _ _ => rfl)
  have hproper : ProperSMul Circle {x : P × E // G x=0 ∧ f1 x=η} := by
    constructor
    exact isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
      continuous_snd isProperMap_snd_of_compactSpace
  let := hproper
  let := a0
  let : CompactSpace S := isCompact_iff_compactSpace.mp hcS
  let j := retainedRecenter G f1 p u η S hS
  have hj : Continuous j := (solutionHomeomorph G f1 p u η).continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hi : Function.Injective j := by
    intro x y h
    exact Subtype.ext (congrArg (fun x : {x : P × E // equation G f1 p u η x=0} => x.val) ((solutionHomeomorph G f1 p u η).injective h))
  have heq : ∀ (z : Circle) (x : S), j (z • x)=z • j x := by
    intro z x
    apply Subtype.ext
    change recenter p u (UniversalCircle4.shiftCircle (0:E) z x.val)=
      UniversalCircle4.shiftCircle u z (recenter p u x.val)
    apply Prod.ext
    · rfl
    · simp only [recenter, UniversalCircle4.shiftCircle, zero_add, sub_zero]
      congr 1
      congr 1
      abel
  obtain ⟨q,hq,hrep,hrange⟩ := InvariantQuotientEmbedding.exists_closed_quotient_embedding
    j hj hi heq
  have hrj : range j=solutionHomeomorph G f1 p u η ''
      {x : {x : P × E // equation G f1 p u η x=0} | x.val ∈ S} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.val,hS x.property⟩,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x.val,hx⟩,rfl⟩
  refine ⟨hq.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_),?_⟩
  · rw [hrange,hrj]
  · exact hrep

end IndexTheory.Index.RecenteredRetainedQuotient
#lint- only unusedArguments simpNF synTaut
