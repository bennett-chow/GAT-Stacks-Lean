/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Metric tensor energy under finite linear combinations. -/
noncomputable section
namespace DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Cauchy–Schwarz for finite linear combinations in the actual metric tensor norm. -/
theorem normSq0S_sum_smul_le (g : SmoothRiemannianMetric I M) (x : M) {s k : ℕ}
    (c : Fin k → ℝ) (T : Fin k → Tensor0SSpace s I x) :
    normSq0S g x s (∑ j, c j • T j) ≤
      (∑ j, c j ^ 2) * ∑ j, normSq0S g x s (T j) := by
  let : InnerProductSpace.Core ℝ (Tensor0SSpace s I x) := (tensor0SMetricData g x s).toCore
  let : NormedAddCommGroup (Tensor0SSpace s I x) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ (Tensor0SSpace s I x) :=
    @InnerProductSpace.ofCore ℝ (Tensor0SSpace s I x) _ _ _
      (tensor0SMetricData g x s).toCore.toCore
  have hn (U : Tensor0SSpace s I x) : ‖U‖ ^ 2 = normSq0S g x s U :=
    tensor0S_norm_sq_eq_normSq0S g x U
  rw [← hn]
  calc
    ‖∑ j, c j • T j‖ ^ 2 ≤ (∑ j, |c j| * ‖T j‖) ^ 2 := by
      apply sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun j _ => by positivity) |>.mpr
      exact (norm_sum_le _ _).trans_eq (by simp only [norm_smul, Real.norm_eq_abs])
    _ ≤ (∑ j, |c j| ^ 2) * ∑ j, ‖T j‖ ^ 2 :=
      sum_mul_sq_le_sq_mul_sq univ (fun j => |c j|) (fun j => ‖T j‖)
    _ = _ := by simp only [sq_abs, hn]
end DifferentialGeometry.Tensor0SBundle
