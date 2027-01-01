/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order

/-! # Concavity of the logarithm of the Hermitian volume -/

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- On a positive matrix, taking a trace after the operator logarithm
gives the real logarithm of the volume coefficient. -/
theorem PosDef.trace_log_volume (ha : A.PosDef) :
    (CFC.log A).trace = (Real.log A.det.re : ℂ) := by
  have det : A.det = ((∏ i, ha.1.eigenvalues i : ℝ) : ℂ) := by
    rw [ha.1.det_eq_prod_eigenvalues, Complex.ofReal_prod]
    rfl
  rw [CFC.log, ha.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal, det,
    Complex.ofReal_re, Real.log_prod (fun i _ => (ha.eigenvalues_pos i).ne'), Complex.ofReal_sum]
  rfl

/-- Trace the operator inequality for the logarithm. The matrices
need not commute. -/
theorem PosDef.log_volume_concave (ha : A.PosDef) (hb : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (sum : s + t = 1) :
    s * Real.log A.det.re + t * Real.log B.det.re ≤
      Real.log (s • A + t • B).det.re := by
  have pos : IsStrictlyPositive (s • A + t • B) :=
    CFC.concaveOn_log.1 ha.isStrictlyPositive hb.isStrictlyPositive hs ht sum
  have h : s • CFC.log A + t • CFC.log B ≤ CFC.log (s • A + t • B) :=
    CFC.concaveOn_log.2 ha.isStrictlyPositive hb.isStrictlyPositive hs ht sum
  have tr : trace (s • CFC.log A + t • CFC.log B) ≤ trace (CFC.log (s • A + t • B)) :=
    (tracePositiveLinearMap ι ℝ ℂ).monotone h
  rw [trace_add, trace_smul,
    trace_smul, ha.trace_log_volume, hb.trace_log_volume,
    (Matrix.isStrictlyPositive_iff_posDef.mp pos).trace_log_volume] at tr
  simpa using (Complex.le_def.mp tr).1

end Matrix
