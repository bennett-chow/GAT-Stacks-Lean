import IndexTheory.Index.PhaseHyperplaneFredholm
import Mathlib.Tactic.Linter
noncomputable section
namespace IndexTheory.Index.PhaseKernelFredholm
open Set Topology
variable {X Y F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The joint equation's literal kernel is the actual phase hyperplane inside
the original equation kernel. This is a bounded equivalence for inherited norms. -/
def jointKernelEquiv (U : X →L[ℝ] F) (L : X →L[ℝ] ℝ) :
    (U.prod L).ker ≃L[ℝ] (L.domRestrict U.ker).ker := by
  let A : (U.prod L).ker →L[ℝ] U.ker :=
    (U.prod L).ker.subtypeL.codRestrict U.ker (by
      intro x
      exact congrArg Prod.fst x.property)
  let B : (U.prod L).ker →L[ℝ] (L.domRestrict U.ker).ker :=
    A.codRestrict _ (by intro x; exact congrArg Prod.snd x.property)
  let C : (L.domRestrict U.ker).ker →L[ℝ] (U.prod L).ker :=
    (U.ker.subtypeL.comp (L.domRestrict U.ker).ker.subtypeL).codRestrict _ (by
      intro x
      exact Prod.ext x.val.property x.property)
  exact ContinuousLinearEquiv.equivOfInverse B C
    (fun x => Subtype.ext rfl) (fun x => Subtype.ext (Subtype.ext rfl))

/-- Adding the transverse phase equation subtracts exactly one from the
Fredholm index of an observable that kills the orbit direction. -/
theorem joint_restriction_fredholm (U : X →L[ℝ] F) (T : X →L[ℝ] Y)
    (hT : (T.domRestrict U.ker).IsFredholm)
    (L : X →L[ℝ] ℝ) (w : X) (hUw : U w = 0) (hTw : T w = 0)
    (hLw : L w ≠ 0) :
    (T.domRestrict (U.prod L).ker).IsFredholm ∧
      (T.domRestrict (U.prod L).ker).toLinearMap.index =
        (T.domRestrict U.ker).toLinearMap.index - 1 ∧
      (Function.Surjective (T.domRestrict (U.prod L).ker) ↔
        Function.Surjective (T.domRestrict U.ker)) := by
  let e := jointKernelEquiv U L
  let p := T.domRestrict U.ker
  let l := L.domRestrict U.ker
  have h := PhaseHyperplaneFredholm.fredholm_index_domRestrict_phase
    p hT l (⟨w,hUw⟩ : U.ker) hTw hLw
  have he : T.domRestrict (U.prod L).ker =
      (p.domRestrict l.ker).comp e.toContinuousLinearMap := by
    ext x
    rfl
  refine ⟨he ▸ h.1.comp e.isFredholm, ?_, ?_⟩
  · rw [he, h.1.index_comp e.isFredholm]
    have hz : e.toContinuousLinearMap.toLinearMap.index = 0 :=
      LinearMap.index_of_bijective e.bijective
    rw [hz, add_zero]
    exact h.2.1
  · rw [he]
    change Function.Surjective ((p.domRestrict l.ker) ∘ e) ↔ Function.Surjective p
    constructor
    · intro hs
      apply h.2.2.mp
      intro y
      obtain ⟨x,hx⟩ := hs y
      exact ⟨e x,hx⟩
    · intro hs
      exact (h.2.2.mpr hs).comp e.surjective

end IndexTheory.Index.PhaseKernelFredholm
#lint- only unusedArguments simpNF synTaut
