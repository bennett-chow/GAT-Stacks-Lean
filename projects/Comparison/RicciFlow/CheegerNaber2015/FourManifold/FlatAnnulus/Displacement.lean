/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! # Displacement of a free finite orthogonal action on the unit sphere -/

noncomputable section
open Finset Function
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite-order linear isometry with zero fixed subspace has uniform displacement
away from the origin. The proof averages a finite orbit and telescopes its successive edges. -/
theorem norm_le_order_mul_displacement (A : E ≃ₗᵢ[ℝ] E) {N : ℕ} (hN : 0 < N) (hpow : A ^ N = 1)
    (hfix : ∀ u : E, A u = u → u = 0) (x : E) : ‖x‖ ≤ (N:ℝ) * dist x (A x) := by
  let z (i : ℕ) : E := (A^i) x
  have hz₀ : z 0 = x := by simp [z]
  have hzN : z N = x := by simp [z,hpow]
  have hz (i : ℕ) : A (z i) = z (i+1) := by
    dsimp only [z]
    rw [pow_succ']
    rfl
  let S := ∑ i ∈ range N, z i
  have hS : S = 0 := by
    apply hfix
    change A (∑ i ∈ range N, z i) = _
    rw [map_sum]
    simp_rw [hz]
    have h := sum_range_succ' z N
    rw [sum_range_succ,hz₀,hzN] at h
    exact add_right_cancel h.symm
  have hd (i : ℕ) : dist x (z i) ≤ (i:ℝ)*dist x (A x) := by
    induction i with
    | zero => simp only [hz₀,dist_self,Nat.cast_zero,zero_mul,le_refl]
    | succ i hi =>
      rw [← hz]
      calc
        _ ≤ dist x (A x) + dist (A x) (A (z i)) := dist_triangle _ _ _
        _ ≤ dist x (A x) + (i:ℝ)*dist x (A x) := by
          rw [A.dist_map]
          exact add_le_add le_rfl hi
        _ = _ := by push_cast; ring
  have hsum : (N:ℝ) • x = ∑ i ∈ range N, (x-z i) := by
    rw [sum_sub_distrib,show (∑ i ∈ range N, z i) = 0 from hS,sub_zero,sum_const,card_range]
    exact_mod_cast (rfl : N • x = N • x)
  have hbound : (N:ℝ)*‖x‖ ≤ (N:ℝ)*((N:ℝ)*dist x (A x)) := by
    calc
      _ = ‖(N:ℝ) • x‖ := by rw [norm_smul,Real.norm_natCast]
      _ = ‖∑ i ∈ range N, (x-z i)‖ := congrArg norm hsum
      _ ≤ ∑ i ∈ range N, ‖x-z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range N, (N:ℝ)*dist x (A x) := by
        apply sum_le_sum
        intro i hi
        rw [← dist_eq_norm]
        exact (hd i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le)
          dist_nonneg)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_mul_le_mul_left hbound (by exact_mod_cast hN)

/-- In particular the displacement is bounded below solely in terms of the order of
the full group, uniformly over every free orthogonal representation. -/
theorem norm_le_group_order_mul_displacement (Γ : Subgroup (E ≃ₗᵢ[ℝ] E)) [Fintype Γ]
    (hfree : ∀ A : Γ, A ≠ 1 → ∀ x : E, A.val x = x → x = 0)
    (A : Γ) (hA : A ≠ 1) (x : E) : ‖x‖ ≤ (Fintype.card Γ : ℝ) * dist x (A.val x) := by
  apply norm_le_order_mul_displacement A.val Fintype.card_pos _ (hfree A hA)
  exact congrArg Subtype.val (pow_card_eq_one (x := A))

end DifferentialGeometry.FourManifold
