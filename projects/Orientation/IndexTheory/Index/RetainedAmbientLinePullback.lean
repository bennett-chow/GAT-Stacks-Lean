import IndexTheory.Index.OrbitLinePullbackOverBase
import IndexTheory.Index.NonzeroPhysicalConfiguration
import IndexTheory.Index.RetainedHopfLine

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.RetainedAmbientLinePullback
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open RetainedPhysicalQuotient BundleLinearHomeomorph
variable {A E : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The pre-excision ambient line restricts to the EXACT line over the given
retained-image identification eQ. No new retained region, quotient equivalence
or line is chosen. This is the very pullback used in RetainedHopfLine.Witness. -/
theorem same_retained_line
    (S₀ : Set (A × E)) (u : E)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ S₀ ↔ x ∈ S₀)
    (T : Set S₀)
    (hT : let a₀ := physicalAction S₀ u hs
      ∀ (z : Circle) x, @SMul.smul Circle S₀ a₀.toSMul z x ∈ T ↔ x ∈ T)
    (hn : ∀ x ∈ T, u+x.val.2≠0) :
    let a₀ := physicalAction S₀ u hs
    let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hT
    let S := ambientRetained T
    let a := physicalAction S u hS
    let := a
    let hnS : ∀ x:S, u+x.val.2≠0 := by
      intro x
      obtain ⟨y,hy,hyx⟩ := x.property
      rw [← hyx]
      exact hn y hy
    let := continuous_actual_action S u a (fun _ _ => rfl)
    let := PhysicalPrincipalBundle.freeAction S u (fun _ _ => rfl) hnS
    let := PhysicalPrincipalBundle.fiberBundle S u (fun _ _ => rfl) hnS
    let := PhysicalPrincipalBundle.principalBundle S u (fun _ _ => rfl) hnS
    let N := NonzeroPhysicalConfiguration.configuration (A := A) u
    let := NonzeroPhysicalConfiguration.action (A := A) u
    let := continuous_actual_action N u (NonzeroPhysicalConfiguration.action u)
      (NonzeroPhysicalConfiguration.action_formula u)
    let := PhysicalPrincipalBundle.freeAction N u
      (NonzeroPhysicalConfiguration.action_formula u) (fun x => x.property)
    let := PhysicalPrincipalBundle.fiberBundle N u
      (NonzeroPhysicalConfiguration.action_formula u) (fun x => x.property)
    let := PhysicalPrincipalBundle.principalBundle N u
      (NonzeroPhysicalConfiguration.action_formula u) (fun x => x.property)
    let I := @Quotient.mk _ (@MulAction.orbitRel Circle S₀ _ a₀) '' T
    ∀ eQ : QuotientBase (X := S) ≃ₜ I,
    let j := fun x : S => (⟨x.val,hnS x⟩ : N)
    let hj : ∀ (z : Circle) x, j (z • x)=z • j x := fun _ _ => rfl
    let b := OrbitLinePullback.baseMap j hj ∘ eQ.symm
    let L := (eQ.symm : I → QuotientBase (X := S)) *ᵖ (Line (X := S) 1)
    IsEmbedding b ∧
      ∃ eL : TotalSpace ℂ L ≃ₜ TotalSpace ℂ (b *ᵖ (Line (X := N) 1)),
        LinearOnFibers _ _ eL := by
  dsimp only
  intro eQ
  let a₀ := physicalAction S₀ u hs
  let hS := ambientRetained_invariant S₀ u hs a₀ (fun _ _ => rfl) T hT
  let S := ambientRetained T
  let a := physicalAction S u hS
  let := a
  let hnS : ∀ x:S, u+x.val.2≠0 := by
    intro x
    obtain ⟨y,hy,hyx⟩ := x.property
    rw [← hyx]
    exact hn y hy
  let := continuous_actual_action S u a (fun _ _ => rfl)
  let := PhysicalPrincipalBundle.freeAction S u (fun _ _ => rfl) hnS
  let := PhysicalPrincipalBundle.fiberBundle S u (fun _ _ => rfl) hnS
  let := PhysicalPrincipalBundle.principalBundle S u (fun _ _ => rfl) hnS
  let N := NonzeroPhysicalConfiguration.configuration (A := A) u
  let := NonzeroPhysicalConfiguration.action (A := A) u
  let := continuous_actual_action N u (NonzeroPhysicalConfiguration.action u)
    (NonzeroPhysicalConfiguration.action_formula u)
  let := PhysicalPrincipalBundle.freeAction N u
    (NonzeroPhysicalConfiguration.action_formula u) (fun x => x.property)
  let := PhysicalPrincipalBundle.fiberBundle N u
    (NonzeroPhysicalConfiguration.action_formula u) (fun x => x.property)
  let := PhysicalPrincipalBundle.principalBundle N u
    (NonzeroPhysicalConfiguration.action_formula u) (fun x => x.property)
  let j := fun x : S => (⟨x.val,hnS x⟩ : N)
  let hj : ∀ (z : Circle) x, j (z • x)=z • j x := fun _ _ => rfl
  have he : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  exact ⟨(OrbitQuotientEmbedding.isEmbedding_baseMap j hj he).comp eQ.symm.isEmbedding,
    OrbitLinePullbackOverBase.homeomorph j hj he.continuous 1 eQ.symm eQ.symm.continuous,
    OrbitLinePullbackOverBase.linear j hj he.continuous 1 eQ.symm eQ.symm.continuous⟩

end IndexTheory.Index.RetainedAmbientLinePullback
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.RetainedAmbientLinePullback.same_retained_line
#print axioms IndexTheory.Index.RetainedAmbientLinePullback.same_retained_line
#lint- only unusedArguments simpNF synTaut
