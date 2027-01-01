/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
/-! # Positive bilinear forms and finite-frame trace bounds

A finite Cauchy-Schwarz argument controls a positive form on any selected
orthonormal span. No ambient finite dimension or invariant subspace is used.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace LinearMap.BilinForm
variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A positive symmetric form on a finite linear combination is bounded by
its diagonal trace times the squared coefficient norm. No invariant span is needed. -/
theorem apply_sum_smul_le_trace (B : LinearMap.BilinForm ℝ V)
    (hB : LinearMap.IsSymm B) (hpos : ∀ z, 0 ≤ B z z) (v : ι → V) (c : ι → ℝ) :
    B (∑ i, c i • v i) (∑ i, c i • v i) ≤
      (∑ i, (c i)^2) * ∑ i, B (v i) (v i) := by
  let z := ∑ i, c i • v i
  have he : B z z = ∑ i, c i * B (v i) z := by
    change B (∑ i, c i • v i) z = _
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hc0 : 0 ≤ ∑ i, (c i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
  have htrace : 0 ≤ ∑ i, B (v i) (v i) := Finset.sum_nonneg (fun i _ => hpos (v i))
  have hsq : (B z z)^2 ≤ ((∑ i, (c i)^2) * ∑ i, B (v i) (v i)) * B z z := by
    calc
      (B z z)^2 = (∑ i, c i * B (v i) z)^2 := congrArg (fun a : ℝ => a^2) he
      _ ≤ (∑ i, (c i)^2) * ∑ i, (B (v i) z)^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun i => B (v i) z)
      _ ≤ (∑ i, (c i)^2) * ∑ i, B (v i) (v i) * B z z :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun i _ => B.apply_sq_le_of_symm hpos hB (v i) z)) hc0
      _ = _ := by rw [← Finset.sum_mul]; ring
  by_cases hz : B z z = 0
  · change B z z ≤ _
    rw [hz]
    exact mul_nonneg hc0 htrace
  · have hp : 0 < B z z := lt_of_le_of_ne (hpos z) (Ne.symm hz)
    change B z z ≤ _
    exact (mul_le_mul_iff_right₀ hp).mp (by nlinarith only [hsq])

/-- Orthonormality for a bilinear form identifies the coefficient square sum. -/
theorem apply_sum_smul_of_orthonormal (B : LinearMap.BilinForm ℝ V) (v : ι → V)
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (c : ι → ℝ) :
    B (∑ i, c i • v i) (∑ i, c i • v i) = ∑ i, (c i)^2 := by
  classical
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hv]
  simp [pow_two]

/-- A positive form is bounded on an orthonormal span by its frame trace. -/
theorem apply_le_trace_mul_of_mem_span (P B : LinearMap.BilinForm ℝ V)
    (hB : LinearMap.IsSymm B) (hpos : ∀ z, 0 ≤ B z z) (v : ι → V)
    (hv : ∀ i j, P (v i) (v j) = if i = j then 1 else 0)
    (z : V) (hz : z ∈ Submodule.span ℝ (Set.range v)) :
    B z z ≤ (∑ i, B (v i) (v i)) * P z z := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  rw [P.apply_sum_smul_of_orthonormal v hv c, mul_comm]
  exact B.apply_sum_smul_le_trace hB hpos v c
end LinearMap.BilinForm
