/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Determinant

/-! # The determinant differential over real parameters -/
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise
namespace RicciFlow.Geometry.Kahler.DeterminantConnection
variable {V n : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype n] [DecidableEq n]

/-- Determinant as a continuous alternating map on rows. -/
def detRows : (n → ℂ) [⋀^n]→L[ℂ] ℂ where
  toAlternatingMap := Matrix.detRowAlternating
  cont := continuous_id.matrix_det

@[simp] theorem detRows_apply (P : Matrix n n ℂ) : detRows P = Matrix.det P := rfl

/-- Derivative of the complex determinant along a real parameter space, with
no invertibility hypothesis. -/
theorem fderiv_det_apply (P : V → Matrix n n ℂ) {x : V}
    (hP : DifferentiableAt ℝ P x) (X : V) :
    fderiv ℝ (fun y => Matrix.det (P y)) x X =
      ∑ i, Matrix.det (Function.update (P x) i (fderiv ℝ (fun y => P y i) x X)) := by
  let ω := (detRows (n := n)).restrictScalars ℝ
  have hrow (i : n) : DifferentiableAt ℝ (fun y => P y i) x := (differentiableAt_pi.mp hP) i
  have h := fderiv_continuousAlternatingMap_apply_apply
    (differentiableAt_const ω) hrow X
  change fderiv ℝ (fun y => (P y).det) x X =
    _ + ∑ i, Matrix.det (Function.update (P x) i (fderiv ℝ (fun y => P y i) x X)) at h
  simpa only [fderiv_const_apply, zero_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, zero_add] using h

end RicciFlow.Geometry.Kahler.DeterminantConnection
