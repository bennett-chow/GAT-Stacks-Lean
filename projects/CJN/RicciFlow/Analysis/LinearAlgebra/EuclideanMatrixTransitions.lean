/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.EuclideanMatrixPerturbation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Euclidean coordinate action and norm estimates for ordered matrix transitions. -/

noncomputable section
open WithLp
open scoped Matrix.Norms.Operator
namespace Matrix

/-- The correctly ordered transition acts on the actual Euclidean coordinate vector. -/
theorem toEuclideanLin_transition_apply {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (hB : B.det ≠ 0)
    (v : EuclideanSpace ℝ (Fin k)) :
    (A * B⁻¹).toEuclideanLin (B.toEuclideanLin v) = A.toEuclideanLin v := by
  change (toLpLin 2 2 (A * B⁻¹)) ((toLpLin 2 2 B) v) = _
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB), mul_one]

/-- A near-identity transition preserves the leading Euclidean coefficient one. -/
theorem norm_toEuclideanLin_le_of_transition_error {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (hB : B.det ≠ 0)
    {η : ℝ} (htransition : ‖A * B⁻¹ - 1‖ ≤ η)
    (v : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin v‖ ≤ (1 + (k : ℝ) * η) * ‖B.toEuclideanLin v‖ := by
  rw [← toEuclideanLin_transition_apply A B hB v]
  simpa only [toEuclideanLin, toLpLin_apply, toLp_ofLp] using
    norm_toLp_mulVec_le_of_sub_one (A * B⁻¹) (ofLp (B.toEuclideanLin v)) htransition

/-- An absolute transition norm gives an explicit Euclidean vector bound. -/
theorem norm_toEuclideanLin_le_of_transition_norm {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (hB : B.det ≠ 0)
    {L : ℝ} (htransition : ‖A * B⁻¹‖ ≤ L)
    (v : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin v‖ ≤ (k : ℝ) * L * ‖B.toEuclideanLin v‖ := by
  have hn : ‖(A * B⁻¹).toEuclideanLin (B.toEuclideanLin v)‖ ≤
      (k : ℝ) * ‖A * B⁻¹‖ * ‖B.toEuclideanLin v‖ := by
    simpa only [toEuclideanLin, toLpLin_apply, toLp_ofLp] using
      norm_toLp_mulVec_le (A * B⁻¹) (ofLp (B.toEuclideanLin v))
  rw [toEuclideanLin_transition_apply A B hB v] at hn
  exact hn.trans (by gcongr)

end Matrix
