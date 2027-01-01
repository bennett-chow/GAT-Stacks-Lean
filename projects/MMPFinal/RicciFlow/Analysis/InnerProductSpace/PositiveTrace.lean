/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Positive bilinear forms are bounded by their trace

The bound uses the trace in an actual orthonormal basis. It does not
substitute a coordinate-basis diagonal sum for the metric trace.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace LinearMap
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
/-- A nonnegative symmetric form is bounded by its orthonormal trace times squared norm. -/
theorem IsPosSemidef.apply_self_le_orthonormal_trace_mul_norm_sq
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : B.IsPosSemidef)
    (e : OrthonormalBasis ι ℝ E) (v : E) :
    B v v ≤ (∑ i, B (e i) (e i)) * ‖v‖ ^ 2 := by
  classical
  have hexp : B v v = ∑ i, ⟪e i, v⟫ * B (e i) v := by
    have hh := congrArg (fun z => B z v) (e.sum_repr' v)
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      using hh.symm
  have hnorm : (∑ i, ⟪e i, v⟫ ^ 2) = ‖v‖ ^ 2 := by
    simpa only [← sq, real_inner_comm v, real_inner_self_eq_norm_sq] using
      e.sum_inner_mul_inner v v
  have hsq : (∑ i, B (e i) v ^ 2) ≤ (∑ i, B (e i) (e i)) * B v v := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := BilinForm.apply_mul_apply_le_of_forall_zero_le B hB.nonneg (e i) v
    have hs : B v (e i) = B (e i) v := hB.eq v (e i)
    rw [hs] at h
    nlinarith only [h]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ⟪e i, v⟫) (fun i => B (e i) v)
  rw [← hexp, hnorm] at hcs
  have hb0 := hB.nonneg v
  by_cases hb : B v v = 0
  · rw [hb]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => hB.nonneg (e i)) (sq_nonneg _)
  · have hbpos : 0 < B v v := lt_of_le_of_ne hb0 (Ne.symm hb)
    have := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖v‖)
    nlinarith
end LinearMap

