/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Bilinear coordinates of actual positive Clifford quadratic frames -/
public section
noncomputable section
open TauCeti
namespace Smoothability

/-- A positive Clifford quadratic isometry recovers coordinates by its original
symmetric bilinear form. No norm on the coordinate model is used. -/
theorem bilin_positiveCliffordFrame_coordinate
    {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (hB : ∀ v w, B v w = B w v)
    (e : (realCliffordForm n 0).IsometryEquiv B.toQuadraticMap)
    (i : Fin n) (v : Fin n → ℝ) :
    B (e (Pi.single i 1)) (e v) = v i := by
  classical
  have hQ (w : Fin n → ℝ) : realCliffordForm n 0 w = ∑ j, w j * w j := by
    rw [realCliffordForm_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [realCliffordWeight_of_lt j.isLt, one_mul]
  have hsum : realCliffordForm n 0 (Pi.single i 1 + v) =
      1 + 2 * v i + realCliffordForm n 0 v := by
    rw [hQ, hQ]
    calc
      ∑ j : Fin n, ((Pi.single i (1 : ℝ) : Fin n → ℝ) + v) j *
        ((Pi.single i (1 : ℝ) : Fin n → ℝ) + v) j =
          ∑ j, (v j * v j + if j = i then 1 + 2 * v i else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j = i
        · subst j
          simp
          ring
        · simp [hji]
      _ = 1 + 2 * v i + ∑ j, v j * v j := by
        rw [Finset.sum_add_distrib]
        simp [add_comm]
  have he := e.map_app (Pi.single i 1 + v)
  have hi := e.map_app (Pi.single i 1)
  have hv := e.map_app v
  change B (e (Pi.single i 1 + v)) (e (Pi.single i 1 + v)) = _ at he
  change B (e (Pi.single i 1)) (e (Pi.single i 1)) = _ at hi
  change B (e v) (e v) = _ at hv
  rw [realCliffordForm_zero_single_one] at hi
  rw [hsum] at he
  simp only [map_add, LinearMap.add_apply] at he
  rw [hB (e v) (e (Pi.single i 1))] at he
  linarith

end Smoothability
