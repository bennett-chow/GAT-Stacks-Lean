/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.MetricFiberData.PositiveTrace
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Hom

/-!
# Metric Hom energy controls evaluation

The actual metric Hom inner product is the trace of the metric adjoint
composition. Positive trace bounds control evaluation on any vector.
-/

noncomputable section
namespace DifferentialGeometry.Tensor0SBundle.MetricFiberData
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
/-- The metric Hom energy bounds evaluation on any vector. -/
theorem inner_apply_self_le_hom_inner_mul
    (DV : MetricFiberData V) (DW : MetricFiberData W) (A : V →ₗ[ℝ] W) (v : V) :
    DW.inner (A v) (A v) ≤ (hom DV DW).inner A A * DV.inner v v := by
  let S := A.dualMap.comp (DW.flat.toLinearMap.comp A)
  have hS : S.IsPosSemidef := by
    constructor
    · constructor
      intro u z
      change DW.inner (A u) (A z) = DW.inner (A z) (A u)
      exact DW.inner_comm _ _
    · constructor
      intro u
      exact DW.inner_nonneg (A u)
  have h := (DV.trace_sharp_comp_nonneg_and_apply_self_le S hS).2 v
  have hv : S v v = DW.inner (A v) (A v) := rfl
  rw [hv] at h
  rw [hom_inner]
  simpa only [S, adjoint, sharp, LinearMap.comp_assoc] using h
end DifferentialGeometry.Tensor0SBundle.MetricFiberData

