/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.ContinuousAdjoint
import RicciFlow.Analysis.NormedAlgebra.ExponentialDerivation
import Mathlib.Algebra.Lie.Derivation.Basic

/-! # Convergent exponentials of Lie derivations

Equip a finite-dimensional real Lie algebra with the norm and topology induced
by a positive inner-product core. The actual convergent operator exponential of
any Lie derivation is a Lie algebra automorphism; no nilpotence is required.
The existing `LieDerivation.exp` in Mathlib instead uses the finite polynomial
exponential of a nilpotent derivation.

This also proves bracket preservation and adjoint conjugation for `exp (ad x)`,
and the corresponding linear Lie-algebra ODE. These are statements about linear
operators. No identification with an integrating Lie group's exponential is
assumed or claimed.
-/

noncomputable section
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [c : InnerProductSpace.Core ℝ L]
attribute [local instance] InnerProductSpace.Core.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)

private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace
private local instance : NormedAlgebra ℚ (L →L[ℝ] L) := NormedAlgebra.restrictScalars ℚ ℝ _
attribute [local instance] LieRing.ofAssociativeRing

namespace LieDerivation

/-- The convergent exponential of any derivation preserves the Lie bracket. -/
theorem exp_map_lie (D : LieDerivation ℝ L L) (x y : L) :
    NormedSpace.exp D.toLinearMap.toContinuousLinearMap ⁅x, y⁆ =
      ⁅NormedSpace.exp D.toLinearMap.toContinuousLinearMap x,
        NormedSpace.exp D.toLinearMap.toContinuousLinearMap y⁆ := by
  exact ContinuousLinearMap.exp_map_bilinear D.toLinearMap.toContinuousLinearMap
    LieAlgebra.continuousAdjoint (fun u v => by
      change D ⁅u, v⁆ = ⁅D u, v⁆ + ⁅u, D v⁆
      exact (D.apply_lie_eq_add u v).trans (add_comm _ _)) x y

/-- The actual convergent exponential of a derivation, bundled as a Lie
algebra equivalence with inverse the exponential of the negative operator. -/
def normedExp (D : LieDerivation ℝ L L) : L ≃ₗ⁅ℝ⁆ L where
  toLinearMap := (NormedSpace.exp D.toLinearMap.toContinuousLinearMap).toLinearMap
  map_lie' := D.exp_map_lie _ _
  invFun x := NormedSpace.exp (-D.toLinearMap.toContinuousLinearMap) x
  left_inv x := by
    change (NormedSpace.exp (-D.toLinearMap.toContinuousLinearMap) *
      NormedSpace.exp D.toLinearMap.toContinuousLinearMap) x = x
    rw [← NormedSpace.exp_add_of_commute
      (Commute.refl D.toLinearMap.toContinuousLinearMap).neg_left,
      neg_add_cancel, NormedSpace.exp_zero, one_apply_eq_self]
  right_inv x := by
    change (NormedSpace.exp D.toLinearMap.toContinuousLinearMap *
      NormedSpace.exp (-D.toLinearMap.toContinuousLinearMap)) x = x
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
      add_neg_cancel, NormedSpace.exp_zero, one_apply_eq_self]

@[simp] theorem normedExp_apply (D : LieDerivation ℝ L L) (x : L) :
    D.normedExp x = NormedSpace.exp D.toLinearMap.toContinuousLinearMap x := rfl

@[simp] theorem normedExp_symm_apply (D : LieDerivation ℝ L L) (x : L) :
    D.normedExp.symm x = NormedSpace.exp (-D.toLinearMap.toContinuousLinearMap) x := rfl

/-- The ordinary adjoint representation transforms by operator conjugation under
the convergent exponential of a derivation. -/
theorem continuousAdjoint_normedExp (D : LieDerivation ℝ L L) (y : L) :
    LieAlgebra.continuousAdjoint (D.normedExp y) =
      NormedSpace.exp D.toLinearMap.toContinuousLinearMap * LieAlgebra.continuousAdjoint y *
        NormedSpace.exp (-D.toLinearMap.toContinuousLinearMap) := by
  ext z
  change ⁅D.normedExp y, z⁆ = D.normedExp ⁅y, D.normedExp.symm z⁆
  rw [LieEquiv.map_lie, D.normedExp.apply_symm_apply]
end LieDerivation

namespace LieAlgebra

/-- An adjoint exponential preserves the bracket by Jacobi. -/
theorem exp_continuousAdjoint_map_lie (x y z : L) :
    NormedSpace.exp (continuousAdjoint x) ⁅y, z⁆ =
      ⁅NormedSpace.exp (continuousAdjoint x) y, NormedSpace.exp (continuousAdjoint x) z⁆ := by
  exact ContinuousLinearMap.exp_map_bilinear (continuousAdjoint x) continuousAdjoint
    (fun u v => leibniz_lie x u v) y z

/-- Exponentiating an adjoint acts on all adjoints by the same operator conjugation. -/
theorem continuousAdjoint_exp_continuousAdjoint (x y : L) :
    continuousAdjoint (NormedSpace.exp (continuousAdjoint x) y) =
      NormedSpace.exp (continuousAdjoint x) * continuousAdjoint y *
        NormedSpace.exp (-continuousAdjoint x) := by
  have hinv : NormedSpace.exp (continuousAdjoint x) *
      NormedSpace.exp (-continuousAdjoint x) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  ext z
  change ⁅NormedSpace.exp (continuousAdjoint x) y, z⁆ =
    NormedSpace.exp (continuousAdjoint x) ⁅y, NormedSpace.exp (-continuousAdjoint x) z⁆
  rw [exp_continuousAdjoint_map_lie, ← mul_apply_eq_comp, hinv, one_apply_eq_self]

/-- The adjoint exponential curve solves the linear Lie-algebra ODE. -/
theorem hasDerivAt_exp_smul_continuousAdjoint_apply (x y : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • continuousAdjoint x) y)
      ⁅x, NormedSpace.exp (t • continuousAdjoint x) y⁆ t := by
  change HasDerivAt (fun s : ℝ => NormedSpace.exp (s • continuousAdjoint x) y)
    (continuousAdjoint x (NormedSpace.exp (t • continuousAdjoint x) y)) t
  simpa only [mul_apply_eq_comp, map_zero, add_zero] using
    (hasDerivAt_exp_smul_const' (continuousAdjoint x) t).clm_apply (hasDerivAt_const t y)
end LieAlgebra
