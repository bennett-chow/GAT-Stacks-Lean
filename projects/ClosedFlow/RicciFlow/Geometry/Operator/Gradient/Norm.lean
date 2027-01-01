/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Intrinsic gradient norm subtraction laws -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- The intrinsic gradient norm satisfies the subtraction triangle inequality. -/
lemma gradient_norm_le_add_sub (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤
      Real.sqrt (g.inner x (gradientFun g h x) (gradientFun g h x)) +
        Real.sqrt (g.inner x (gradientFun g (fun y => f y - h y) x)
          (gradientFun g (fun y => f y - h y) x)) := by
  have he : gradientFun g f x = gradientFun g h x + gradientFun g (fun y => f y - h y) x := by
    rw [gradientFun_sub g hf hh]
    abel
  conv_lhs => rw [he]
  exact g.gNorm_add_le x _ _
end
end DifferentialGeometry

namespace DifferentialGeometry
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Reversing a differentiable difference preserves its intrinsic gradient norm. -/
lemma gradient_norm_sub_comm (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    Real.sqrt (g.inner x (gradientFun g (fun y => f y - h y) x)
      (gradientFun g (fun y => f y - h y) x)) =
    Real.sqrt (g.inner x (gradientFun g (fun y => h y - f y) x)
      (gradientFun g (fun y => h y - f y) x)) := by
  have he : gradientFun g (fun y => f y - h y) x =
      (-1 : ℝ) • gradientFun g (fun y => h y - f y) x := by
    rw [gradientFun_sub g hf hh, gradientFun_sub g hh hf, neg_one_smul, neg_sub]
  rw [he, Geometry.Riemannian.sqrt_inner_smul]
  norm_num
end
end DifferentialGeometry
