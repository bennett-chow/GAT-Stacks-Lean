/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Operator conjugation by a linear isometry

Conjugation by an isometry and its adjoint preserves the operator norm, products,
and positive powers. Surjectivity is not required. The map need not preserve
the identity: its value on the identity is the orthogonal range projection.
-/

noncomputable section
namespace LinearIsometry
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Conjugation by a linear isometry and its adjoint, as a linear isometry of operators. -/
def conjOperator (e : E →ₗᵢ[𝕜] F) : (E →L[𝕜] E) →ₗᵢ[𝕜] (F →L[𝕜] F) where
  toFun T := e.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap.adjoint)
  map_add' S T := by ext x; simp
  map_smul' c T := by ext x; simp
  norm_map' T := by
    let A := e.toContinuousLinearMap
    have hAE (x : E) : A.adjoint (A x) = x :=
      congrArg (fun L => L x) e.adjoint_comp_self
    have hA : ‖A.adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact e.norm_toContinuousLinearMap_le
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
      intro y
      change ‖e (T (A.adjoint y))‖ ≤ _
      rw [e.norm_map]
      calc
        ‖T (A.adjoint y)‖ ≤ ‖T‖ * ‖A.adjoint y‖ := T.le_opNorm _
        _ ≤ ‖T‖ * ‖y‖ := mul_le_mul_of_nonneg_left
          (by simpa only [one_mul] using A.adjoint.le_of_opNorm_le hA y) (norm_nonneg T)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have h := (A.comp (T.comp A.adjoint)).le_opNorm (A x)
      change ‖e (T (A.adjoint (A x)))‖ ≤ _ at h
      rw [hAE, e.norm_map] at h
      have he : ‖A x‖ = ‖x‖ := e.norm_map x
      rw [he] at h
      exact h

/-- The conjugated operator acts by the isometry, the original operator, and the adjoint. -/
@[simp]
theorem conjOperator_apply (e : E →ₗᵢ[𝕜] F)
    (T : E →L[𝕜] E) (y : F) :
    e.conjOperator T y = e (T (e.toContinuousLinearMap.adjoint y)) := rfl

/-- Isometric conjugation preserves operator multiplication. -/
theorem conjOperator_mul (e : E →ₗᵢ[𝕜] F) (S T : E →L[𝕜] E) :
    e.conjOperator (S * T) = e.conjOperator S *
      e.conjOperator T := by
  have hAE (x : E) : e.toContinuousLinearMap.adjoint (e x) = x :=
    congrArg (fun L => L x) e.adjoint_comp_self
  apply ContinuousLinearMap.ext
  intro y
  simp only [conjOperator_apply, mul_apply_eq_comp, hAE]

/-- Isometric conjugation preserves every strictly positive natural power. -/
theorem conjOperator_pow (e : E →ₗᵢ[𝕜] F) (T : E →L[𝕜] E)
    (k : ℕ) (hk : 0 < k) : e.conjOperator (T ^ k) =
      e.conjOperator T ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ T (k + 1), conjOperator_mul, ih]
    exact (pow_succ _ (k + 1)).symm
end LinearIsometry
