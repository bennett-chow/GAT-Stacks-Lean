/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.ContinuousAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The metric Koszul product of a real Lie algebra

An actual positive inner product determines the bilinear Koszul product and its
algebraic curvature expression. A bracket bound `κ` gives the bounds `3κ/2` and
`6κ²`. These are the algebraic estimates in main28, Lemma `gr18:curvature`.

The definitions are on the finite-dimensional Lie algebra. Identifying them with
the Levi-Civita connection and Riemann tensor of a left-invariant group metric is
a separate geometric step; no such identification is assumed here.
-/

noncomputable section

open scoped RealInnerProductSpace

namespace LieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [c : InnerProductSpace.Core ℝ L]

attribute [local instance] InnerProductSpace.Core.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)

/-- The bilinear Koszul product determined by the actual adjoint operators. -/
def koszulProduct : L →L[ℝ] L →L[ℝ] L :=
  let A : L →L[ℝ] L →L[ℝ] L :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap.comp continuousAdjoint
  (1 / 2 : ℝ) • (continuousAdjoint - A - A.flip)

theorem koszulProduct_apply (x y : L) : koszulProduct x y =
    (1 / 2 : ℝ) • (⁅x, y⁆ - (continuousAdjoint x).adjoint y -
      (continuousAdjoint y).adjoint x) := rfl

/-- The usual Koszul formula with the derivatives of invariant metric coefficients zero. -/
theorem two_inner_koszulProduct (x y z : L) :
    2 * ⟪koszulProduct x y, z⟫ =
      ⟪⁅x, y⁆, z⟫ - ⟪⁅y, z⁆, x⟫ + ⟪⁅z, x⁆, y⟫ := by
  rw [koszulProduct_apply]
  simp only [real_inner_smul_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    continuousAdjoint_apply]
  rw [← lie_skew z x, inner_neg_left, real_inner_comm y ⁅x, z⁆,
    real_inner_comm x ⁅y, z⁆]
  ring

/-- The antisymmetric part of the Koszul product is the actual bracket. -/
theorem koszulProduct_sub_swap (x y : L) :
    koszulProduct x y - koszulProduct y x = ⁅x, y⁆ := by
  rw [koszulProduct_apply, koszulProduct_apply, ← lie_skew y x]
  module

/-- The operator in the second Koszul slot is skew adjoint. -/
theorem inner_koszulProduct_add_inner (x y z : L) :
    ⟪koszulProduct x y, z⟫ + ⟪y, koszulProduct x z⟫ = 0 := by
  have h1 := two_inner_koszulProduct x y z
  have h2 := two_inner_koszulProduct x z y
  have hs : ⟪y, koszulProduct x z⟫ = ⟪koszulProduct x z, y⟫ := real_inner_comm _ _
  rw [hs]
  simp only [← lie_skew z x, ← lie_skew z y, ← lie_skew y x,
    inner_neg_left] at h1 h2
  linarith

/-- The actual adjoint of `ad x` has the same bracket-induced operator estimate. -/
theorem norm_adjoint_continuousAdjoint_apply_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : L, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖) (x y : L) :
    ‖(continuousAdjoint x).adjoint y‖ ≤ κ * ‖x‖ * ‖y‖ := by
  calc
    ‖(continuousAdjoint x).adjoint y‖ ≤ ‖(continuousAdjoint x).adjoint‖ * ‖y‖ :=
      ((continuousAdjoint x).adjoint).le_opNorm y
    _ = ‖continuousAdjoint x‖ * ‖y‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ κ * ‖x‖ * ‖y‖ :=
      mul_le_mul_of_nonneg_right (norm_continuousAdjoint_le hκ hbracket x) (norm_nonneg y)

/-- A bracket bound controls the full bilinear Koszul product, with constant `3/2`. -/
theorem norm_koszulProduct_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : L, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖) (x y : L) :
    ‖koszulProduct x y‖ ≤ (3 / 2 * κ) * ‖x‖ * ‖y‖ := by
  rw [koszulProduct_apply, norm_smul]
  norm_num only [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2 : ℝ) * ‖⁅x, y⁆ - (continuousAdjoint x).adjoint y -
        (continuousAdjoint y).adjoint x‖ ≤
        (1 / 2 : ℝ) * (‖⁅x, y⁆‖ + ‖(continuousAdjoint x).adjoint y‖ +
          ‖(continuousAdjoint y).adjoint x‖) := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (1 / 2 : ℝ) * (κ * ‖x‖ * ‖y‖ + κ * ‖x‖ * ‖y‖ + κ * ‖y‖ * ‖x‖) := by
      gcongr
      · exact hbracket x y
      · exact norm_adjoint_continuousAdjoint_apply_le hκ hbracket x y
      · exact norm_adjoint_continuousAdjoint_apply_le hκ hbracket y x
    _ = (3 / 2 * κ) * ‖x‖ * ‖y‖ := by ring

/-- The algebraic curvature of the metric Koszul product, in the convention
`R(x,y)z = K_x K_y z - K_y K_x z - K_[x,y] z`. -/
def koszulCurvature (x y z : L) : L :=
  koszulProduct x (koszulProduct y z) - koszulProduct y (koszulProduct x z) -
    koszulProduct ⁅x, y⁆ z

/-- The algebraic curvature is bounded quadratically by the bilinear bracket norm. -/
theorem norm_koszulCurvature_le {κ : ℝ} (hκ : 0 ≤ κ)
    (hbracket : ∀ x y : L, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖) (x y z : L) :
    ‖koszulCurvature x y z‖ ≤ (6 * κ ^ 2) * ‖x‖ * ‖y‖ * ‖z‖ := by
  have hK := norm_koszulProduct_le hκ hbracket
  calc
    ‖koszulCurvature x y z‖ ≤ ‖koszulProduct x (koszulProduct y z)‖ +
        ‖koszulProduct y (koszulProduct x z)‖ + ‖koszulProduct ⁅x, y⁆ z‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (3 / 2 * κ) * ‖x‖ * ‖koszulProduct y z‖ +
        (3 / 2 * κ) * ‖y‖ * ‖koszulProduct x z‖ +
        (3 / 2 * κ) * ‖⁅x, y⁆‖ * ‖z‖ :=
      add_le_add (add_le_add (hK x _) (hK y _)) (hK ⁅x, y⁆ z)
    _ ≤ (3 / 2 * κ) * ‖x‖ * ((3 / 2 * κ) * ‖y‖ * ‖z‖) +
        (3 / 2 * κ) * ‖y‖ * ((3 / 2 * κ) * ‖x‖ * ‖z‖) +
        (3 / 2 * κ) * (κ * ‖x‖ * ‖y‖) * ‖z‖ := by
      gcongr
      · exact hK y z
      · exact hK x z
      · exact hbracket x y
    _ = (6 * κ ^ 2) * ‖x‖ * ‖y‖ * ‖z‖ := by ring

end LieAlgebra
