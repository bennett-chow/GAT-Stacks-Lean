import Continuation.DeterminantThom.Bundle.Associated.Equivariant
import Continuation.DeterminantThom.Topology.GroupAction.Hom
import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-! # Principal and associated-bundle constructions
Selected original declarations with fixed source provenance. -/

open Set

namespace Representation

section Group

variable {k G P W : Type*} [Semiring k] [Group G] [Torsor G P]
  [AddCommMonoid W] [Module k W] [TopologicalSpace W]

def evalContinuousLinearEquiv (ρ : Representation k G W) (hρ : ∀ g, Continuous (ρ g))
    (p : P) : (P →ₑ[ρ] W) ≃L[k] W where
  __ := ρ.evalLinearEquiv p
  continuous_toFun := MulActionHom.continuous_eval p
  continuous_invFun := MulActionHom.continuous_iff.mpr (fun q => hρ (q /ₛ p))

@[simp]
theorem evalContinuousLinearEquiv_apply (ρ : Representation k G W)
    (hρ : ∀ g, Continuous (ρ g)) (p : P) (f : P →ₑ[ρ] W) :
    ρ.evalContinuousLinearEquiv hρ p f = f p := rfl

@[simp]
theorem evalContinuousLinearEquiv_symm_apply (ρ : Representation k G W)
    (hρ : ∀ g, Continuous (ρ g)) (p q : P) (w : W) :
    (ρ.evalContinuousLinearEquiv hρ p).symm w q = ρ (q /ₛ p) w := rfl

end Group

end Representation
