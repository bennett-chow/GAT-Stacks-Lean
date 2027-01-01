/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the regular and retained opens on a point.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Regularity and nonempty opens of an integral scheme of dimension zero -/

open AlgebraicGeometry

namespace MMPCheck

/-- In dimension zero the generic point has no proper specialization.
Every stalk is therefore the function field and every nonempty open is the whole scheme. -/
theorem point_scheme (X : Scheme.{0}) [IsIntegral X] (hd : Order.krullDim X = 0) :
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ∧ ∀ G : X.Opens, Nonempty G → G = ⊤ := by
  have he (x : X) : x = genericPoint X := by
    have hx := Scheme.le_iff_specializes.mpr (genericPoint_specializes x)
    have h := Scheme.le_iff_specializes.mp
      (Order.krullDim_nonpos_iff_forall_isMax.mp hd.le x hx)
    exact (h.antisymm (genericPoint_specializes x)).eq
  constructor
  · intro x
    rw [he x]
    change IsRegularLocalRing X.functionField
    infer_instance
  rintro G ⟨y⟩
  apply top_unique
  intro x _
  rw [(he x).trans (he y.val).symm]
  exact y.property

end MMPCheck
