/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric

/-! Finite dual-basis expansion of actual cotangent tensors. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A geometric covector is the finite sum of its tangent-basis values
multiplied by the corresponding actual dual cotangent tensors. -/
theorem cotangent_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] {x : M}
    (b : Module.Basis ι ℝ (TangentSpace I x)) (α : Tensor0SSpace 1 I x) :
    α = ∑ i, α (fun _ => b i) • dualToCotangent (b.dualBasis i) := by
  apply cotangentToDualLinear_injective
  rw [map_sum]
  simp only [map_smul, cotangentToDualLinear_apply, cotangentToDual_dualToCotangent]
  simpa only [Module.Basis.dualBasis_repr, cotangentToDual_apply] using
    (b.dualBasis.sum_repr (cotangentToDual α)).symm

end RicciFlow.Geometry.Metric
