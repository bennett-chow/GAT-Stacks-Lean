import Mathlib.Topology.VectorBundle.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.BundleLinearHomeomorph
open Bundle
variable {B : Type*} (E E' E'' : B → Type*)
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [∀ b, AddCommMonoid (E'' b)] [∀ b, Module ℂ (E'' b)] [∀ b, TopologicalSpace (E'' b)]
  [TopologicalSpace (TotalSpace ℂ E)] [TopologicalSpace (TotalSpace ℂ E')]
  [TopologicalSpace (TotalSpace ℂ E'')]

/-- A single total-space homeomorphism is tied to actual continuous complex-
linear equivalences on every fiber, with exact base and representative equality. -/
def LinearOnFibers (e : TotalSpace ℂ E ≃ₜ TotalSpace ℂ E') : Prop :=
  ∀ b, ∃ L : E b ≃L[ℂ] E' b, ∀ v, e ⟨b,v⟩=⟨b,L v⟩

variable {E E' E''}
theorem trans (e : TotalSpace ℂ E ≃ₜ TotalSpace ℂ E')
    (e' : TotalSpace ℂ E' ≃ₜ TotalSpace ℂ E'')
    (he : LinearOnFibers E E' e) (he' : LinearOnFibers E' E'' e') :
    LinearOnFibers E E'' (e.trans e') := by
  intro b
  obtain ⟨L,hL⟩ := he b
  obtain ⟨L',hL'⟩ := he' b
  refine ⟨L.trans L',?_⟩
  intro v
  change e' (e ⟨b,v⟩)=_
  rw [hL,hL']
  rfl

theorem symm (e : TotalSpace ℂ E ≃ₜ TotalSpace ℂ E') (he : LinearOnFibers E E' e) :
    LinearOnFibers E' E e.symm := by
  intro b
  obtain ⟨L,hL⟩ := he b
  refine ⟨L.symm,?_⟩
  intro v
  apply e.injective
  rw [e.apply_symm_apply,hL,L.apply_symm_apply]

end IndexTheory.Index.BundleLinearHomeomorph
#lint- only unusedArguments simpNF synTaut
