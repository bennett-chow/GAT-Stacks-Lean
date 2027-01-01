/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Invariance of the time trace under a fixed change of frame -/

noncomputable section
open Set Matrix
open scoped Matrix BigOperators
namespace RicciFlow.Analysis.Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The metric trace is unchanged by a fixed invertible change of frame,
including different finite coordinate index types. -/
theorem trace_inv_mul_congruence
    (G B : Matrix κ κ ℝ) (P : Matrix κ ι ℝ) (Q : Matrix ι κ ℝ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hG : IsUnit G.det) :
    trace ((Pᵀ * G * P)⁻¹ * (Pᵀ * B * P)) = trace (G⁻¹ * B) := by
  have htr : Qᵀ * Pᵀ = 1 := by rw [← transpose_mul, hPQ, transpose_one]
  have hinv : (Pᵀ * G * P)⁻¹ = Q * G⁻¹ * Qᵀ := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = Q * G⁻¹ * (Qᵀ * Pᵀ) * G * P := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [htr, Matrix.mul_one]
        rw [Matrix.mul_assoc Q G⁻¹ G, Matrix.nonsing_inv_mul G hG,
          Matrix.mul_one, hQP]
  rw [hinv]
  calc
    _ = trace ((Q * G⁻¹ * B) * P) := by
      congr 1
      calc
        _ = Q * G⁻¹ * (Qᵀ * Pᵀ) * B * P := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [htr, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc, hPQ, Matrix.one_mul]

/-- Within-time derivatives transform by the same fixed congruence. Agreement
on the actual time set suffices, so arbitrary off-slab values cannot affect the
endpoint trace. -/
theorem trace_inv_mul_derivWithin_congruence
    (G : ℝ → Matrix κ κ ℝ) (H : ℝ → Matrix ι ι ℝ)
    (P : Matrix κ ι ℝ) (Q : Matrix ι κ ℝ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1)
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) (hS : UniqueDiffWithinAt ℝ S t)
    (hG : IsUnit (G t).det)
    (hd : ∀ i j, DifferentiableWithinAt ℝ (fun r => G r i j) S t)
    (heq : ∀ r ∈ S, H r = Pᵀ * G r * P) :
    trace ((H t)⁻¹ * Matrix.of (fun i j => derivWithin (fun r => H r i j) S t)) =
      trace ((G t)⁻¹ * Matrix.of (fun i j => derivWithin (fun r => G r i j) S t)) := by
  let B : Matrix κ κ ℝ := Matrix.of (fun i j => derivWithin (fun r => G r i j) S t)
  have hderiv (i j : ι) :
      HasDerivWithinAt (fun r => (Pᵀ * G r * P) i j) ((Pᵀ * B * P) i j) S t := by
    simp only [Matrix.mul_apply]
    apply HasDerivWithinAt.fun_sum
    intro k _
    apply HasDerivWithinAt.mul_const
    apply HasDerivWithinAt.fun_sum
    intro l _
    exact (hd l k).hasDerivWithinAt.const_mul (Pᵀ i l)
  have hmat : Matrix.of (fun i j => derivWithin (fun r => H r i j) S t) =
      Pᵀ * B * P := by
    ext i j
    exact ((hderiv i j).congr (fun r hr => congrArg (fun A => A i j) (heq r hr))
      (congrArg (fun A => A i j) (heq t ht))).derivWithin hS
  rw [heq t ht, hmat]
  exact trace_inv_mul_congruence (G t) B P Q hPQ hQP hG
end RicciFlow.Analysis.Matrix
