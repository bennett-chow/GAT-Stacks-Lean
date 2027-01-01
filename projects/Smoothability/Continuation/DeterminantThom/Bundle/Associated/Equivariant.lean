import Mathlib.Algebra.Torsor.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.RepresentationTheory.Basic

/-! # Principal and associated-bundle constructions
Selected original declarations with fixed source provenance. -/

open Set

namespace MulActionHom

variable {G N P W : Type*} [Group G] [Monoid N] [Torsor G P] [MulAction N W]

def evalEquiv (φ : G →* N) (p : P) : (P →ₑ[φ] W) ≃ W where
  toFun f := f p
  invFun w :=
    { toFun := fun q => φ (q /ₛ p) • w
      map_smul' := fun g q => by rw [smul_sdiv_assoc, map_mul, mul_smul] }
  left_inv f := by
    ext q
    exact (map_smulₛₗ f (q /ₛ p) p).symm.trans (congrArg f (sdiv_smul q p))
  right_inv w := by
    change φ (p /ₛ p) • w = w
    simp

@[simp]
theorem evalEquiv_apply (φ : G →* N) (p : P) (f : P →ₑ[φ] W) :
    evalEquiv φ p f = f p := rfl

@[simp]
theorem evalEquiv_symm_apply (φ : G →* N) (p q : P) (w : W) :
    (evalEquiv φ p).symm w q = φ (q /ₛ p) • w := rfl

end MulActionHom

namespace Representation

section Group

variable {k G P W : Type*} [Semiring k] [Group G] [Torsor G P]
  [AddCommMonoid W] [Module k W]

def evalLinearEquiv (ρ : Representation k G W) (p : P) : (P →ₑ[ρ] W) ≃ₗ[k] W where
  __ := MulActionHom.evalEquiv ρ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalLinearEquiv_apply (ρ : Representation k G W) (p : P) (f : P →ₑ[ρ] W) :
    evalLinearEquiv ρ p f = f p := rfl

@[simp]
theorem evalLinearEquiv_symm_apply (ρ : Representation k G W) (p q : P) (w : W) :
    (evalLinearEquiv ρ p).symm w q = ρ (q /ₛ p) w := rfl

end Group

end Representation
