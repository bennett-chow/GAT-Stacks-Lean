import IndexTheory.Index.InvariantOpenQuotientEmbedding
import IndexTheory.Index.UniversalCircle4
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalPhaseQuotientPatch
open Set Topology

/-- The literal nonzero-functional phase patch in any actual physical-spinor
solution level is an invariant open subset. It embeds openly into the full
original orbit quotient with exact representatives and image. -/
theorem actual_phase_patch {P E : Type*} [NormedAddCommGroup P]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set (P × E)) (u : E) (a : MulAction Circle S)
    (hc : @ContinuousSMul Circle S a.toSMul _ _)
    (ha : ∀ (z : Circle) (x : S), (@SMul.smul Circle S a.toSMul z x).val=UniversalCircle4.shiftCircle u z x.val)
    (ℓ : E →L[ℂ] ℂ) :
    let := a
    ∃ hs : ∀ (z : Circle) x,
      z • x ∈ {x : S | ℓ (u+x.val.2)≠0} ↔ x ∈ {x : S | ℓ (u+x.val.2)≠0},
    letI aP := CompactCircleSolutionQuotient.invariantSetAction {x : S | ℓ (u+x.val.2)≠0}
      (fun z x => z • x) (one_smul Circle) mul_smul hs
    ∃ j : UniversalCircleQuotient4.orbitQuotient aP → UniversalCircleQuotient4.orbitQuotient a,
      IsOpenEmbedding j ∧
      (∀ x : {x : S | ℓ (u+x.val.2)≠0},
        j (Quotient.mk (MulAction.orbitRel Circle _) x)=
          Quotient.mk (MulAction.orbitRel Circle S) x.val) ∧
      Set.range j=Quotient.mk (MulAction.orbitRel Circle S) '' {x : S | ℓ (u+x.val.2)≠0} := by
  let := a
  let := hc
  have hs : ∀ (z : Circle) (x : S),
      z • x ∈ {x : S | ℓ (u+x.val.2)≠0} ↔ x ∈ {x : S | ℓ (u+x.val.2)≠0} := by
    intro z x
    change ℓ (u+(z • x).val.2)≠0 ↔ ℓ (u+x.val.2)≠0
    have hax : (z • x).val=UniversalCircle4.shiftCircle u z x.val := ha z x
    rw [hax]
    have hp : u+(UniversalCircle4.shiftCircle u z x.val).2=(z : ℂ) • (u+x.val.2) := by
      dsimp [UniversalCircle4.shiftCircle]
      abel
    rw [hp,map_smul]
    simp only [smul_eq_mul,mul_ne_zero_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Circle.coe_ne_zero z,h⟩
  refine ⟨hs,InvariantOpenQuotientEmbedding.invariant_open_patch _ ?_ hs⟩
  exact isOpen_ne.preimage (ℓ.continuous.comp (continuous_const.add continuous_subtype_val.snd))
end IndexTheory.Index.PhysicalPhaseQuotientPatch
#lint- only unusedArguments simpNF synTaut
