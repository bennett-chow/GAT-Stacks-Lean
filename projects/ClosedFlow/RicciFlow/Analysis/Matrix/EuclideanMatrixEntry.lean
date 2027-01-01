/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Every real matrix entry is bounded by its Euclidean operator norm -/
set_option autoImplicit false
noncomputable section
namespace RicciFlow.Analysis.Matrix

/-- This uses the actual Euclidean continuous linear map norm, rather
than the distinct entrywise or Frobenius matrix norms. -/
theorem abs_entry_le_toEuclideanCLM_norm {k : ℕ}
    (A : _root_.Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    |A i j| ≤ ‖_root_.Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ := by
  let e : EuclideanSpace ℝ (Fin k) := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hval : (_root_.Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A e) i = A i j := by
    simp [e, _root_.Matrix.ofLp_toEuclideanCLM, _root_.Matrix.mulVec, dotProduct,
      PiLp.single_apply]
  have hh := (PiLp.norm_apply_le
    (_root_.Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A e) i).trans
      ((_root_.Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A).le_opNorm e)
  rw [hval, he, mul_one, Real.norm_eq_abs] at hh
  exact hh
end RicciFlow.Analysis.Matrix
