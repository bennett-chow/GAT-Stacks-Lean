import IndexTheory.Index.InvariantOpenQuotientEmbedding
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.EquivariantProductQuotient
open Set Topology

/-- A genuine equivariant Circle-product trivialization identifies the actual
orbit quotient with its slice, with both original quotient/subspace topologies.
No quotient manifold or pre-existing global section is assumed. -/
def quotientSliceHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction Circle X] (e : X ≃ₜ Circle × Y)
    (heq : ∀ (z : Circle) x, e (z • x)=(z*(e x).1,(e x).2)) :
    Quotient (MulAction.orbitRel Circle X) ≃ₜ Y where
  toFun := Quotient.lift (fun x => (e x).2) (by
    rintro x y ⟨z,hz⟩
    have h := congrArg (fun x => (e x).2) hz
    rw [heq] at h
    exact h.symm)
  invFun y := Quotient.mk _ (e.symm (1,y))
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      refine ⟨((e x).1)⁻¹,?_⟩
      apply e.injective
      rw [heq,e.apply_symm_apply,inv_mul_cancel]
      rfl
  right_inv y := by change (e (e.symm (1,y))).2=y; rw [e.apply_symm_apply]
  continuous_toFun := continuous_quot_lift _ (continuous_snd.comp e.continuous)
  continuous_invFun := continuous_quot_mk.comp
    (e.symm.continuous.comp (continuous_const.prodMk continuous_id))

@[simp] theorem quotientSliceHomeomorph_mk {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction Circle X]
    (e : X ≃ₜ Circle × Y)
    (heq : ∀ (z : Circle) x, e (z • x)=(z*(e x).1,(e x).2)) (x : X) :
    quotientSliceHomeomorph e heq (Quotient.mk _ x)=(e x).2 := rfl

/-- The local slice embeds openly into the SAME full quotient when its upstairs
phase patch is invariant and open. The exact representatives are retained. -/
theorem slice_open_embedding {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction Circle X] [MulAction Circle Z] [ContinuousConstSMul Circle Z]
    (i : X → Z) (hi : IsOpenEmbedding i)
    (hi_eq : ∀ (z : Circle) x, i (z • x)=z • i x)
    (e : X ≃ₜ Circle × Y)
    (heq : ∀ (z : Circle) x, e (z • x)=(z*(e x).1,(e x).2)) :
    ∃ j : Y → Quotient (MulAction.orbitRel Circle Z), IsOpenEmbedding j ∧
      (∀ y, j y=Quotient.mk _ (i (e.symm (1,y)))) ∧
      range j=Quotient.mk (MulAction.orbitRel Circle Z) '' range i := by
  obtain ⟨q,hq,hrep,hrange⟩ :=
    InvariantOpenQuotientEmbedding.exists_open_quotient_embedding i hi hi_eq
  let s := quotientSliceHomeomorph e heq
  refine ⟨q ∘ s.symm,hq.comp s.symm.isOpenEmbedding,?_,?_⟩
  · intro y
    exact hrep _
  · rw [range_comp,s.symm.surjective.range_eq,image_univ,hrange]
end IndexTheory.Index.EquivariantProductQuotient
#lint- only unusedArguments simpNF synTaut
