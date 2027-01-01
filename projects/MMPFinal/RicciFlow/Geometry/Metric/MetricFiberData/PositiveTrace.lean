/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.PositiveTrace
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Positive trace bounds in a metric fiber

The trace is that of the actual endomorphism obtained by raising one
index with the metric duality. Both trace nonnegativity and the quadratic
form bound hold, including in dimension zero.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace DifferentialGeometry.Tensor0SBundle.MetricFiberData
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
/-- The metric-raised trace of a positive semidefinite form is nonnegative and bounds it. -/
theorem trace_sharp_comp_nonneg_and_apply_self_le (D : MetricFiberData V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : B.IsPosSemidef) :
    0 ≤ LinearMap.trace ℝ V (D.sharp.toLinearMap.comp B) ∧
      ∀ v, B v v ≤ LinearMap.trace ℝ V (D.sharp.toLinearMap.comp B) * D.inner v v := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module ℝ V := inferInstance
  let _ : InnerProductSpace.Core ℝ V := D.toCore
  let _ : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ addV modV D.toCore
  let _ : AddCommGroup V := addV
  let _ : Module ℝ V := modV
  let _ : InnerProductSpace ℝ V :=
    @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  let e := stdOrthonormalBasis ℝ V
  have hi (v w : V) : ⟪v, (D.sharp.toLinearMap.comp B) w⟫ = B w v := by
    rw [toCore_inner D, D.inner_comm]
    change D.flat (D.flat.symm (B w)) v = B w v
    rw [LinearEquiv.apply_symm_apply]
  have ht : LinearMap.trace ℝ V (D.sharp.toLinearMap.comp B) =
      ∑ i, B (e i) (e i) := by
    rw [LinearMap.trace_eq_sum_inner _ e]
    exact Finset.sum_congr rfl fun i _ => hi (e i) (e i)
  constructor
  · rw [ht]
    exact Finset.sum_nonneg fun i _ => hB.nonneg (e i)
  · intro v
    rw [ht, ← toCore_inner D, real_inner_self_eq_norm_sq]
    exact hB.apply_self_le_orthonormal_trace_mul_norm_sq B e v
end DifferentialGeometry.Tensor0SBundle.MetricFiberData

