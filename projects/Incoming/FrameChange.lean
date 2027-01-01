/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of rational volume forms in the incoming theorem.
-/
import CanonicalOrders

/-! # Changing the rational differential frame

The top form of Q' is the top form of Q multiplied by a = Q.det Q'.
The coefficient of a fixed tuple of differentials is therefore multiplied
by the inverse of a. On the resolution the factor is the inverse of e a.
-/

open AlgebraicGeometry KaehlerDifferential

namespace MMPCheck.Projective

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluate the alternating determinant map on an arbitrary tuple,
including a tuple with vanishing determinant. -/
theorem frame_det_change {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q Q' : Module.Basis ι K V) (v : ι → V) :
    Q'.det v = (Q.det Q')⁻¹ * Q.det v := by
  have h : Q.det v = Q.det Q' * Q'.det v :=
    AlternatingMap.congr_fun (Q.det.eq_smul_basis_det Q') v
  rw [h, inv_mul_cancel_left₀ (Q.isUnit_det Q').ne_zero]

variable {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M] [Algebra ℂ X.functionField]

/-- The minor function of the source stalk in the new rational frame. -/
theorem frame_minor_change
    (Q Q' : Module.Basis ι X.functionField (KaehlerDifferential ℂ X.functionField)) (x : X) :
    (fun u : ι → X.presheaf.stalk x => Q'.det fun j =>
      D ℂ X.functionField (algebraMap (X.presheaf.stalk x) X.functionField (u j))) =
    fun u => (Q.det Q')⁻¹ * Q.det (fun j =>
      D ℂ X.functionField (algebraMap (X.presheaf.stalk x) X.functionField (u j))) := by
  funext u
  exact frame_det_change Q Q' _

/-- Pull the functions back to the original field before differentiating
and send the resulting determinant to the field of the resolution. -/
theorem frame_minor_change_map
    (Q Q' : Module.Basis ι X.functionField (KaehlerDifferential ℂ X.functionField))
    (e : X.functionField ≃+* M.functionField) (y : M) :
    (fun u : ι → M.presheaf.stalk y => e (Q'.det fun j =>
      D ℂ X.functionField (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u j))))) =
    fun u => (e (Q.det Q'))⁻¹ * e (Q.det fun j =>
      D ℂ X.functionField (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u j)))) := by
  funext u
  let v := fun j => D ℂ X.functionField
    (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u j)))
  exact (congrArg e (frame_det_change Q Q' v)).trans (by rw [map_mul, map_inv₀])

end MMPCheck.Projective
