import IndexTheory.Index.NonzeroPhysicalConfiguration

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.NonzeroPhysicalLineRestriction
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open NonzeroPhysicalConfiguration
variable {A E : Type*} [NormedAddCommGroup A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  (S : Set (A × E)) (u : E) [MulAction Circle S]
  (ha : ∀ (z : Circle) (x : S), (z • x).val=UniversalCircle4.shiftCircle u z x.val)
  (hn : ∀ x : S, u+x.val.2≠0)

/-- Every actual invariant nonzero locus embeds in the full pre-excision
configuration quotient. Its entire physical weight-one line is the literal
pullback of the constructed ambient line; the inverse is restriction of
actual equivariant functions. No compactness or smooth atlas is assumed. -/
theorem ambient_line_restricts :
    let T := configuration (A := A) u
    let := action (A := A) u
    let j := fun x : S => (⟨x.val,hn x⟩ : T)
    let hj : ∀ (z : Circle) x, j (z • x)=z • j x := fun z x =>
      Subtype.ext ((ha z x).trans (action_formula u z (j x)).symm)
    let := RetainedPhysicalQuotient.continuous_actual_action S u inferInstance ha
    let := RetainedPhysicalQuotient.continuous_actual_action T u (action u) (action_formula u)
    let := PhysicalPrincipalBundle.freeAction S u ha hn
    let := PhysicalPrincipalBundle.freeAction T u (action_formula u) (fun x => x.property)
    let := PhysicalPrincipalBundle.fiberBundle S u ha hn
    let := PhysicalPrincipalBundle.fiberBundle T u (action_formula u) (fun x => x.property)
    let := PhysicalPrincipalBundle.principalBundle S u ha hn
    let := PhysicalPrincipalBundle.principalBundle T u (action_formula u) (fun x => x.property)
    let := (ambientLine (A := A) u).totalSpaceTopology
    IsEmbedding (OrbitLinePullback.baseMap j hj) ∧
      ∃ e : TotalSpace ℂ (Line (X := S) 1) ≃ₜ
        TotalSpace ℂ (OrbitLinePullback.baseMap j hj *ᵖ (Line (X := T) 1)),
        (∀ s, (e s).proj=s.proj) ∧
        (∀ s, e.symm s=⟨s.proj,OrbitLinePullback.restrict j hj 1 s.proj s.snd⟩) := by
  dsimp only
  let T := configuration (A := A) u
  let := action (A := A) u
  let j := fun x : S => (⟨x.val,hn x⟩ : T)
  let hj : ∀ (z : Circle) x, j (z • x)=z • j x := fun z x =>
    Subtype.ext ((ha z x).trans (action_formula u z (j x)).symm)
  let := RetainedPhysicalQuotient.continuous_actual_action S u inferInstance ha
  let := RetainedPhysicalQuotient.continuous_actual_action T u (action u) (action_formula u)
  let := PhysicalPrincipalBundle.freeAction S u ha hn
  let := PhysicalPrincipalBundle.freeAction T u (action_formula u) (fun x => x.property)
  let := PhysicalPrincipalBundle.fiberBundle S u ha hn
  let := PhysicalPrincipalBundle.fiberBundle T u (action_formula u) (fun x => x.property)
  let := PhysicalPrincipalBundle.principalBundle S u ha hn
  let := PhysicalPrincipalBundle.principalBundle T u (action_formula u) (fun x => x.property)
  let := (ambientLine (A := A) u).totalSpaceTopology
  have he : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hc : Continuous j := he.continuous
  refine ⟨OrbitQuotientEmbedding.isEmbedding_baseMap j hj he,
    OrbitLinePullbackHomeomorph.homeomorph j hj hc 1,
    OrbitLinePullbackHomeomorph.homeomorph_proj j hj hc 1,?_⟩
  intro s
  exact congrArg (TotalSpace.mk s.proj)
    (congrFun (OrbitLinePullback.fiberEquiv_eq_restrict j hj 1 s.proj) s.snd)

end IndexTheory.Index.NonzeroPhysicalLineRestriction
#lint- only unusedArguments simpNF synTaut
