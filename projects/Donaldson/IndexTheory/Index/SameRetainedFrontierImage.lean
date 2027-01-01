import IndexTheory.Index.SameRetainedOriginalImage
import IndexTheory.Index.RetainedFrontierRepresentatives
import IndexTheory.Index.RetainedFrontierOrbit
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SameRetainedFrontierImage
open Set Topology
open RecenterSolutionQuotient ReducibleEquationRecenter RetainedRadiusLocalization
open RetainedPhysicalQuotient
variable {P E F Z K : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedAddCommGroup Z]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

omit [IsScalarTower ℝ ℂ E] in
/-- The exact same retained-image homeomorphism carries the ENTIRE original
upstairs frontier image to the entire ambient original quotient frontier,
regarded in its retained subtype. This is a proved set equality, not a chosen
boundary designation. -/
theorem entire_frontier_image
    (G : P × E → F) (f1 : P × E → Z) (p : P) (u : E) (η : Z)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ {x | G x=0 ∧ f1 x=η} ↔
      x ∈ {x | G x=0 ∧ f1 x=η})
    (π : (P × E) →L[ℝ] K) (δ r : ℝ)
    (hf : ∀ (z : Circle) x, equation G f1 p u η (UniversalCircle4.shiftCircle (0:E) z x)=0 ↔
      equation G f1 p u η x=0)
    (hπ : ∀ (z : Circle) x, ‖π (UniversalCircle4.shiftCircle (0:E) z x)‖=‖π x‖)
    (hc : IsCompact (LocalGraphExcision.exterior (equation G f1 p u η) π δ r))
    (hT : let a1 := originalSolutionAction G f1 u η hs
      ∀ (z : Circle) (x : {x : P × E // G x=0 ∧ f1 x=η}),
        @SMul.smul Circle _ a1.toSMul z x ∈
          solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior (equation G f1 p u η) π δ r ↔
        x ∈ solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior (equation G f1 p u η) π δ r) :
    let f := equation G f1 p u η
    let S := retainedSet f π δ r
    let a0 := physicalAction S (0:E) (retainedSet_invariant f π δ r hf hπ)
    let a1 := originalSolutionAction G f1 u η hs
    let T := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior f π δ r
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1) '' T
    ∀ eQ : UniversalCircleQuotient4.orbitQuotient a0 ≃ₜ I,
      (∀ x : S, (eQ (@Quotient.mk S (@MulAction.orbitRel Circle S _ a0) x)).val=
        @Quotient.mk _ (@MulAction.orbitRel Circle _ _ a1)
          (solutionHomeomorph G f1 p u η ⟨x.val,x.property.1⟩)) →
      eQ '' RetainedFrontierOrbit.frontierImage f π δ r a0={y : I | y.val ∈ frontier I} := by
  dsimp only
  intro eQ hrep
  let f := equation G f1 p u η
  let S := retainedSet f π δ r
  let a0 := physicalAction S (0:E) (retainedSet_invariant f π δ r hf hπ)
  let a1 := originalSolutionAction G f1 u η hs
  let := a1
  let : ContinuousSMul Circle {x : P × E // G x=0 ∧ f1 x=η} :=
    continuous_actual_action _ u a1 (fun _ _ => rfl)
  let eS := solutionHomeomorph G f1 p u η
  let T := eS '' LocalGraphExcision.exterior f π δ r
  ext y
  constructor
  · rintro ⟨q,⟨x,hx,rfl⟩,rfl⟩
    change (eQ (@Quotient.mk S (@MulAction.orbitRel Circle S _ a0) x)).val ∈
      frontier (Quotient.mk (MulAction.orbitRel Circle _) '' T)
    rw [hrep,← OrbitExcisionFrontier.image_frontier_invariant T hT]
    refine ⟨eS ⟨x.val,x.property.1⟩,?_,rfl⟩
    rw [← eS.image_frontier]
    exact ⟨⟨x.val,x.property.1⟩,hx,rfl⟩
  · intro hy
    obtain ⟨x,hx,hxT,hqx⟩ := RetainedFrontierRepresentatives.exists_frontier_representative
      eS (LocalGraphExcision.exterior f π δ r) hc hT y.val hy
    let xS : S := ⟨x.val,x.property,hxT⟩
    refine ⟨@Quotient.mk S (@MulAction.orbitRel Circle S _ a0) xS,⟨xS,hx,rfl⟩,?_⟩
    apply Subtype.ext
    rw [hrep]
    exact hqx
end IndexTheory.Index.SameRetainedFrontierImage
#lint- only unusedArguments simpNF synTaut
