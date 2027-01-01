/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Effective quotients under surjective reparametrization -/

namespace QuotientGroup

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- A surjective change of parameters identifies the quotients by the actual kernels. -/
noncomputable def quotientKerEquivOfComp (f : G →* H) (hf : Function.Surjective f)
    (ρ : H →* K) : G ⧸ (ρ.comp f).ker ≃* H ⧸ ρ.ker :=
  (quotientMulEquivOfEq (by ext g; simp)).trans
    (quotientKerEquivOfSurjective ((mk' ρ.ker).comp f)
      ((mk'_surjective ρ.ker).comp hf))

/-- The quotient equivalence uses the specified homomorphism on representatives. -/
@[simp] theorem quotientKerEquivOfComp_mk (f : G →* H) (hf : Function.Surjective f)
    (ρ : H →* K) (g : G) :
    quotientKerEquivOfComp f hf ρ (mk g) = mk (f g) := rfl

/-- Descended representations commute with this exact effective-group equivalence. -/
theorem kerLift_quotientKerEquivOfComp (f : G →* H) (hf : Function.Surjective f)
    (ρ : H →* K) (g : G ⧸ (ρ.comp f).ker) :
    kerLift ρ (quotientKerEquivOfComp f hf ρ g) = kerLift (ρ.comp f) g := by
  induction g using QuotientGroup.induction_on with
  | H g => rfl

/-- The inverse equivalence commutes with the same descended representations. -/
theorem kerLift_quotientKerEquivOfComp_symm (f : G →* H) (hf : Function.Surjective f)
    (ρ : H →* K) (g : H ⧸ ρ.ker) :
    kerLift (ρ.comp f) ((quotientKerEquivOfComp f hf ρ).symm g) = kerLift ρ g := by
  simpa only [MulEquiv.apply_symm_apply] using
    (kerLift_quotientKerEquivOfComp f hf ρ ((quotientKerEquivOfComp f hf ρ).symm g)).symm

/-- A faithful representation has the original group as its effective quotient. -/
def quotientKerEquivOfInjective (ρ : G →* K) (hρ : Function.Injective ρ) :
    G ⧸ ρ.ker ≃* G :=
  (quotientMulEquivOfEq (ρ.ker_eq_bot_iff.mpr hρ)).trans quotientBot

/-- Faithful effective reduction keeps each original representative. -/
@[simp] theorem quotientKerEquivOfInjective_mk (ρ : G →* K) (hρ : Function.Injective ρ)
    (g : G) : quotientKerEquivOfInjective ρ hρ (mk g) = g := rfl

/-- The faithful reduction preserves the actual representation. -/
theorem apply_quotientKerEquivOfInjective (ρ : G →* K) (hρ : Function.Injective ρ)
    (g : G ⧸ ρ.ker) : ρ (quotientKerEquivOfInjective ρ hρ g) = kerLift ρ g := by
  induction g using QuotientGroup.induction_on with
  | H g => rfl

end QuotientGroup
