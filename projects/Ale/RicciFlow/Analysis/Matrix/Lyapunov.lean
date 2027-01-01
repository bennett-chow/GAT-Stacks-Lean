/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Tactic.Linarith

/-! # The Lyapunov equation for positive definite real matrices

The linear operator `X ↦ P * X + X * P` is invertible for positive definite `P`.
Its restriction to symmetric matrices is the derivative of the squaring map,
the algebraic input for smooth positive square roots and polar decomposition.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Lyapunov operator associated with a square real matrix. -/
def lyapunov (P : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  LinearMap.mulLeft ℝ P + LinearMap.mulRight ℝ P

@[simp]
theorem lyapunov_apply (P X : Matrix n n ℝ) : lyapunov P X = P * X + X * P := rfl

/-- A positive definite matrix has no nonzero solution of the homogeneous
Lyapunov equation, including among nonsymmetric matrices. -/
theorem PosDef.eq_zero_of_lyapunov_eq_zero {P X : Matrix n n ℝ} (hP : P.PosDef)
    (hX : lyapunov P X = 0) : X = 0 := by
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hP.isHermitian.eigenvectorUnitary)
  have hdiag : e P = diagonal (RCLike.ofReal ∘ hP.isHermitian.eigenvalues) :=
    hP.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hh := congrArg e hX
  simp only [lyapunov_apply, map_add, map_mul, map_zero, hdiag] at hh
  apply e.injective
  rw [map_zero]
  ext i j
  have hij := congrFun (congrFun hh i) j
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply,
    Function.comp_apply] at hij
  change hP.isHermitian.eigenvalues i * e X i j +
    e X i j * hP.isHermitian.eigenvalues j = 0 at hij
  have hp : 0 < hP.isHermitian.eigenvalues i + hP.isHermitian.eigenvalues j :=
    add_pos (hP.eigenvalues_pos i) (hP.eigenvalues_pos j)
  have hz : (hP.isHermitian.eigenvalues i + hP.isHermitian.eigenvalues j) * e X i j = 0 := by
    nlinarith only [hij]
  exact (mul_eq_zero.mp hz).resolve_left hp.ne'

/-- Positive definiteness makes the Lyapunov operator injective. -/
theorem PosDef.lyapunov_injective {P : Matrix n n ℝ} (hP : P.PosDef) :
    Function.Injective (lyapunov P) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro X hX
  exact hP.eq_zero_of_lyapunov_eq_zero hX

/-- Positive definiteness makes the Lyapunov operator bijective. -/
theorem PosDef.lyapunov_bijective {P : Matrix n n ℝ} (hP : P.PosDef) :
    Function.Bijective (lyapunov P) :=
  ⟨hP.lyapunov_injective, LinearMap.surjective_of_injective hP.lyapunov_injective⟩

omit [DecidableEq n] in
/-- Every right hand side has exactly one solution. -/
theorem PosDef.existsUnique_lyapunov_eq {P : Matrix n n ℝ} (hP : P.PosDef)
    (B : Matrix n n ℝ) : ∃! X, P * X + X * P = B := by
  classical
  obtain ⟨X, hX⟩ := hP.lyapunov_bijective.surjective B
  exact ⟨X, hX, fun Y hY => hP.lyapunov_injective (hY.trans hX.symm)⟩

omit [DecidableEq n] in
/-- Symmetric right hand sides have a unique symmetric solution. -/
theorem PosDef.existsUnique_isHermitian_lyapunov_eq {P B : Matrix n n ℝ}
    (hP : P.PosDef) (hB : B.IsHermitian) :
    ∃! X, X.IsHermitian ∧ P * X + X * P = B := by
  obtain ⟨X, hX, huniq⟩ := hP.existsUnique_lyapunov_eq B
  have ht : P * Xᴴ + Xᴴ * P = B := by
    have hh := congrArg Matrix.conjTranspose hX
    simpa only [conjTranspose_add, conjTranspose_mul, hP.isHermitian.eq, hB.eq,
      add_comm] using hh
  exact ⟨X, ⟨huniq Xᴴ ht, hX⟩, fun Y hY => huniq Y hY.2⟩

end Matrix
