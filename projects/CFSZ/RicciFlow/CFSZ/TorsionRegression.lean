/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.NormNum

/-!
# Regression against the prime-only torsion inference

The groups Z/2 × Z/8 and Z/4 × Z/4 have the same order, and the same dimensions
modulo every prime, but are not isomorphic. The nonisomorphism is proved below;
the prime-quotient dimension comparison is explained in the blueprint.
-/

namespace RicciFlow.CFSZ

/-- The order equality used in the erroneous inference does hold in this example. -/
theorem torsion_example_cardinality :
    Fintype.card (ZMod 2 × ZMod 8) = Fintype.card (ZMod 4 × ZMod 4) := by
  norm_num

/-- An element of order eight obstructs the alleged direct-double identification. -/
theorem torsion_example_not_isomorphic :
    ¬ Nonempty ((ZMod 2 × ZMod 8) ≃+ (ZMod 4 × ZMod 4)) := by
  rintro ⟨e⟩
  have hfour : (4 : ZMod 4) = 0 := by decide
  have htarget : (4 : ℕ) • e (0, 1) = 0 := by
    ext <;> simp [nsmul_eq_mul, hfour]
  have hsource : (4 : ℕ) • ((0, 1) : ZMod 2 × ZMod 8) = 0 := by
    apply e.injective
    rw [map_nsmul, map_zero]
    exact htarget
  have h := congrArg Prod.snd hsource
  norm_num [nsmul_eq_mul] at h
  exact (by decide : (4 : ZMod 8) ≠ 0) h

end RicciFlow.CFSZ
