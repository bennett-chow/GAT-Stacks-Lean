/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.HermitianVolumeBasis
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smoothness of the positive complex phase -/

public section
open scoped ContDiff
namespace Smoothability

/-- Rotation to positive real phase is real smooth at every nonzero complex number. -/
theorem contDiffAt_complexPositivePhase {n : ℕ∞ω} (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ n complexPositivePhase z := by
  have hc : ContDiffAt ℝ n (starRingEnd ℂ) z := Complex.conjCLE.contDiff.contDiffAt
  have hn : ContDiffAt ℝ n (fun w : ℂ => ‖w‖⁻¹) z :=
    (contDiffAt_norm ℂ hz).inv (norm_ne_zero_iff.mpr hz)
  have hd := hn.smul hc
  convert hd using 1
  funext w
  simp [complexPositivePhase, Complex.real_smul, div_eq_mul_inv, mul_comm]

/-- The original phase function is real smooth on the punctured complex plane. -/
theorem contDiffOn_complexPositivePhase {n : ℕ∞ω} :
    ContDiffOn ℝ n complexPositivePhase {z | z ≠ 0} :=
  fun z hz => (contDiffAt_complexPositivePhase z hz).contDiffWithinAt

end Smoothability
