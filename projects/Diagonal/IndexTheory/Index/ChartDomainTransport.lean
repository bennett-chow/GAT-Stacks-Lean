import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.ChartDomainTransport
open Set
variable {X Y V W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace V] [TopologicalSpace W]

/-- Transport an actual chart along an actual homeomorphism of its domain. -/
def transport (e : X ≃ₜ Y) (c : OpenPartialHomeomorph X V) : OpenPartialHomeomorph Y V :=
  e.symm.toOpenPartialHomeomorph.trans c

@[simp] theorem source (e : X ≃ₜ Y) (c : OpenPartialHomeomorph X V) :
    (transport e c).source=e '' c.source := by
  ext y
  change (y ∈ univ ∧ e.symm y ∈ c.source) ↔ y ∈ e '' c.source
  simp only [mem_univ,true_and]
  constructor
  · intro hy
    exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
  · rintro ⟨x,hx,rfl⟩
    simpa only [e.symm_apply_apply] using hx

@[simp] theorem target (e : X ≃ₜ Y) (c : OpenPartialHomeomorph X V) :
    (transport e c).target=c.target := by
  ext v
  change (v ∈ c.target ∧ c.symm v ∈ univ) ↔ v ∈ c.target
  simp

@[simp] theorem apply (e : X ≃ₜ Y) (c : OpenPartialHomeomorph X V) (y : Y) :
    transport e c y=c (e.symm y) := rfl

@[simp] theorem symm_apply (e : X ≃ₜ Y) (c : OpenPartialHomeomorph X V) (v : V) :
    (transport e c).symm v=e (c.symm v) := rfl

/-- Domain transport preserves the COMPLETE chart transition, including its
source, target and whole forward/inverse functions. -/
theorem transition (e : X ≃ₜ Y) (c : OpenPartialHomeomorph X V)
    (d : OpenPartialHomeomorph X W) :
    (transport e c).symm.trans (transport e d)=c.symm.trans d := by
  apply OpenPartialHomeomorph.ext
  · intro v
    change d (e.symm (e (c.symm v)))=d (c.symm v)
    rw [e.symm_apply_apply]
  · intro w
    change c (e.symm (e (d.symm w)))=c (d.symm w)
    rw [e.symm_apply_apply]
  · ext v
    simp only [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
      target,source,mem_inter_iff,mem_preimage,symm_apply]
    rw [e.injective.mem_set_image]
end IndexTheory.Index.ChartDomainTransport
#lint- only unusedArguments simpNF synTaut
