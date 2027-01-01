/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Normed

/-! Ordered noncommutative products and two-sided matrix transition chains. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Operator

section NormedRing
variable {R : Type*} [NormedRing R]

/-- The multiplication order is preserved in this noncommutative error bound. -/
theorem norm_mul_sub_one_le_errors (A B : R) :
    ‖A * B - 1‖ ≤ ‖A - 1‖ + ‖B - 1‖ + ‖A - 1‖ * ‖B - 1‖ := by
  have he : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by
    noncomm_ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le _ _))

/-- Ordered products accumulate near-identity errors without assuming the
factors commute. -/
theorem norm_list_prod_sub_one_le {a : ℝ} (ha : 0 ≤ a)
    (L : List R) (hL : ∀ A ∈ L, ‖A - 1‖ ≤ a) :
    ‖L.prod - 1‖ ≤ (1 + a) ^ L.length - 1 := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have hA := hL A (by simp)
    have hrest : ∀ B ∈ L, ‖B - 1‖ ≤ a := fun B hB => hL B (by simp [hB])
    have hprod := ih hrest
    have hp0 : 0 ≤ (1 + a) ^ L.length - 1 :=
      sub_nonneg.mpr (one_le_pow₀ (by linarith))
    simp only [List.prod_cons, List.length_cons]
    calc
      _ ≤ ‖A - 1‖ + ‖L.prod - 1‖ + ‖A - 1‖ * ‖L.prod - 1‖ :=
        norm_mul_sub_one_le_errors A L.prod
      _ ≤ a + ((1 + a) ^ L.length - 1) + a * ((1 + a) ^ L.length - 1) := by
        gcongr
      _ = _ := by rw [pow_succ]; ring

end NormedRing

namespace Matrix

/-- Two-sided chaining retains the coordinate-action order: the small-scale
matrix occurs on the left in the forward transition. -/
theorem norm_transition_chain_sub_one_le {k : ℕ} (T : ℕ → Matrix (Fin k) (Fin k) ℝ)
    {a : ℝ} (ha : 0 ≤ a) (N : ℕ)
    (hdet : ∀ j, j ≤ N → (T j).det ≠ 0)
    (hstep : ∀ j, j < N → ‖T (j + 1) * (T j)⁻¹ - 1‖ ≤ a ∧
      ‖T j * (T (j + 1))⁻¹ - 1‖ ≤ a) :
    ‖T N * (T 0)⁻¹ - 1‖ ≤ (1 + a) ^ N - 1 ∧
      ‖T 0 * (T N)⁻¹ - 1‖ ≤ (1 + a) ^ N - 1 := by
  induction N with
  | zero =>
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet 0 le_rfl))]
    simp
  | succ N ih =>
    obtain ⟨hfor, hback⟩ := ih (fun j hj => hdet j (by omega))
      (fun j hj => hstep j (by omega))
    obtain ⟨hsfor, hsback⟩ := hstep N (by omega)
    have hinv : (T N)⁻¹ * T N = 1 :=
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet N (by omega)))
    have hF : T (N + 1) * (T 0)⁻¹ =
        (T (N + 1) * (T N)⁻¹) * (T N * (T 0)⁻¹) := by
      simp only [mul_assoc, ← mul_assoc (T N)⁻¹ (T N), hinv, one_mul]
    have hB : T 0 * (T (N + 1))⁻¹ =
        (T 0 * (T N)⁻¹) * (T N * (T (N + 1))⁻¹) := by
      simp only [mul_assoc, ← mul_assoc (T N)⁻¹ (T N), hinv, one_mul]
    have hp0 : 0 ≤ (1 + a) ^ N - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    constructor
    · rw [hF]
      calc
        _ ≤ ‖T (N + 1) * (T N)⁻¹ - 1‖ + ‖T N * (T 0)⁻¹ - 1‖ +
            ‖T (N + 1) * (T N)⁻¹ - 1‖ * ‖T N * (T 0)⁻¹ - 1‖ :=
          norm_mul_sub_one_le_errors _ _
        _ ≤ a + ((1 + a) ^ N - 1) + a * ((1 + a) ^ N - 1) := by gcongr
        _ = _ := by rw [pow_succ]; ring
    · rw [hB]
      calc
        _ ≤ ‖T 0 * (T N)⁻¹ - 1‖ + ‖T N * (T (N + 1))⁻¹ - 1‖ +
            ‖T 0 * (T N)⁻¹ - 1‖ * ‖T N * (T (N + 1))⁻¹ - 1‖ :=
          norm_mul_sub_one_le_errors _ _
        _ ≤ ((1 + a) ^ N - 1) + a + ((1 + a) ^ N - 1) * a := by gcongr
        _ = _ := by rw [pow_succ]; ring

end Matrix

