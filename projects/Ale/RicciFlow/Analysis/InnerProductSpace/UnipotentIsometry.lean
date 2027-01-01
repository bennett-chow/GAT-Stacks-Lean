/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
/-! # Rigidity of unipotent isometries

Preservation of the inner product makes the kernel of the identity defect
stable under powers. This proves rigidity without a spectral decomposition.
-/

noncomputable section
namespace LinearIsometryEquiv
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
private theorem defect_zero_of_square_zero (U : E ≃ₗᵢ[𝕜] E) (x : E)
    (h : (ContinuousLinearMap.id 𝕜 E - U.toContinuousLinearEquiv.toContinuousLinearMap)
      ((ContinuousLinearMap.id 𝕜 E - U.toContinuousLinearEquiv.toContinuousLinearMap) x) = 0) :
    (ContinuousLinearMap.id 𝕜 E - U.toContinuousLinearEquiv.toContinuousLinearMap) x = 0 := by
  let y := (ContinuousLinearMap.id 𝕜 E - U.toContinuousLinearEquiv.toContinuousLinearMap) x
  have hUy : U y = y := by
    change y - U y = 0 at h
    exact (sub_eq_zero.mp h).symm
  have hh : inner 𝕜 y y = 0 := calc
    inner 𝕜 y y = inner 𝕜 (x - U x) y := rfl
    _ = inner 𝕜 x y - inner 𝕜 (U x) y := inner_sub_left _ _ _
    _ = 0 := by
      have hi := U.inner_map_map x y
      rw [hUy] at hi
      rw [hi, sub_self]
  exact (inner_self_eq_zero).mp hh

/-- An orthogonal or unitary operator whose difference from the identity is
nilpotent is the identity. No finite-dimensional or completeness hypothesis is
needed, and the exponent-zero case is included. -/
theorem eq_one_of_one_sub_pow_eq_zero (U : E ≃ₗᵢ[𝕜] E) {d : ℕ}
    (h : (ContinuousLinearMap.id 𝕜 E - U.toContinuousLinearEquiv.toContinuousLinearMap) ^ d = 0) :
    U = 1 := by
  let A := ContinuousLinearMap.id 𝕜 E - U.toContinuousLinearEquiv.toContinuousLinearMap
  have hker : ∀ k : ℕ, ∀ x : E, (A ^ k) x = 0 → A x = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [pow_zero, one_apply_eq_self] at hx
      rw [hx]
      exact A.map_zero
    | succ k ih =>
      intro x hx
      rw [pow_succ, mul_apply_eq_comp] at hx
      exact defect_zero_of_square_zero U x (ih (A x) hx)
  ext x
  have hx : (A ^ d) x = 0 := congrArg (fun T : E →L[𝕜] E => T x) h
  exact (sub_eq_zero.mp (hker d x hx)).symm
end LinearIsometryEquiv
