/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Defs
import DifferentialGeometry.Analysis.FiniteDimensional.QuadraticNormBound

/-! # Operator bounds for a prescribed positive definite metric

Reuse the actual metric data, with no background norm or dimension factor.
-/
noncomputable section
namespace DifferentialGeometry.Tensor0SBundle.MetricFiberData
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A symmetric operator bounded on the metric quadratic form is bounded on
vectors by the same constant, including zero-dimensional spaces. -/
theorem sqrt_inner_map_le_of_abs_inner_self_le
    (D : MetricFiberData V) (T : V →ₗ[ℝ] V)
    (hT : D.IsSymmetric T)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v, |D.inner (T v) v| ≤ C * D.inner v v) (v : V) :
    Real.sqrt (D.inner (T v) (T v)) ≤ C * Real.sqrt (D.inner v v) := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module ℝ V := inferInstance
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ addV modV D.toCore
  let : AddCommGroup V := addV
  let : Module ℝ V := modV
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  let L : V →L[ℝ] V := T.toContinuousLinearMap
  have hsymm : L.IsSymmetric := fun x y => hT x y
  have hquad (x : V) : |Inner.inner ℝ (L x) x| ≤ C * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hbound x
  have hnorm := DifferentialGeometry.Analysis.opNorm_le_of_abs_inner_self_le L hsymm C hC hquad
  have h := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))
  simpa only [norm_eq_sqrt_real_inner, D.toCore_inner] using! h

end DifferentialGeometry.Tensor0SBundle.MetricFiberData
end
