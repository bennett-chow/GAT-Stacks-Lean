/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.DeterminantGauge
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import RicciFlow.LinearAlgebra.Matrix.DeterminantTraceDifferential

/-! # Determinant derivative and the traced vector connection gauge law. -/
noncomputable section
open scoped BigOperators Matrix.Norms.Elementwise
namespace RicciFlow.Geometry.Kahler.DeterminantConnection
variable {V n : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype n] [DecidableEq n]

/-- Jacobi's formula for a real differentiable family of complex matrices. -/
theorem fderiv_det_eq_det_mul_trace (P : V → Matrix n n ℂ) {x : V}
    (hP : DifferentiableAt ℝ P x) (hinv : IsUnit (P x).det) (X : V) :
    fderiv ℝ (fun y => (P y).det) x X =
      (P x).det * ((P x)⁻¹ * (fderiv ℝ P x X)).trace := by
  rw [fderiv_det_apply P hP X]
  simp_rw [fderiv_apply hP, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  exact Matrix.sum_det_updateRow_eq_det_mul_trace (P x) (fderiv ℝ P x X) hinv

/-- The trace of the actual vector-connection change-of-frame formula is the
line-connection change-of-frame formula for the determinant transition. -/
theorem trace_changeFrame (P : V → Matrix n n ℂ) {x : V}
    (hP : DifferentiableAt ℝ P x) (hinv : IsUnit (P x).det)
    (A B : Matrix n n ℂ) (X : V)
    (hB : B = (P x)⁻¹ * A * P x + (P x)⁻¹ * fderiv ℝ P x X) :
    B.trace = A.trace + (P x).det⁻¹ * fderiv ℝ (fun y => (P y).det) x X := by
  rw [hB, Matrix.trace_add, Matrix.trace_mul_cycle, (P x).mul_nonsing_inv hinv,
    Matrix.one_mul, fderiv_det_eq_det_mul_trace P hP hinv X]
  have hn : (P x).det ≠ 0 := hinv.ne_zero
  field_simp

/-- Jacobi's formula for the determinant function itself. -/
theorem fderiv_det_matrix (P Q : Matrix n n ℂ) (hinv : IsUnit P.det) :
    fderiv ℝ (fun U : Matrix n n ℂ => U.det) P Q = P.det * (P⁻¹ * Q).trace := by
  let ω := (detRows (n := n)).restrictScalars ℝ
  have h := (ω.hasFDerivAt P).fderiv
  change fderiv ℝ (fun U : Matrix n n ℂ => U.det) P = _ at h
  rw [h]
  change (ω.toContinuousMultilinearMap.linearDeriv (fun i => P i)) (fun i => Q i) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  exact Matrix.sum_det_updateRow_eq_det_mul_trace P Q hinv

section Manifold
open scoped Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Jacobi's formula on a real manifold. -/
theorem mvfderiv_det_eq_det_mul_trace (P : M → (n → n → ℂ)) {x : M}
    (hP : MDifferentiableAt I 𝓘(ℝ, n → n → ℂ) P x)
    (hinv : IsUnit (Matrix.det (P x))) (X : TangentSpace I x) :
    mvfderiv I (fun y => Matrix.det (P y)) x X =
      Matrix.det (P x) * Matrix.trace
        (Matrix.addMonoidHomMulLeft (@Inv.inv (Matrix n n ℂ) Matrix.inv (P x))
          (mvfderiv I P x X)) := by
  have hg : DifferentiableAt ℝ (fun Q : n → n → ℂ => Matrix.det Q) (P x) :=
    ((detRows (n := n)).restrictScalars ℝ).hasFDerivAt (P x) |>.differentiableAt
  have hc := mvfderiv_comp x hg.mdifferentiableAt hP
  have hc' : mvfderiv I (fun y => Matrix.det (P y)) x =
      (fderiv ℝ (fun Q : n → n → ℂ => Matrix.det Q) (P x)).comp (mvfderiv I P x) := by
    rw [mvfderiv_eq_fderiv] at hc
    simpa only [mvfderiv, ContinuousLinearMap.comp_assoc, Function.comp_def] using hc
  rw [hc', ContinuousLinearMap.comp_apply]
  exact fderiv_det_matrix (P x) (mvfderiv I P x X) hinv

end Manifold
end RicciFlow.Geometry.Kahler.DeterminantConnection
