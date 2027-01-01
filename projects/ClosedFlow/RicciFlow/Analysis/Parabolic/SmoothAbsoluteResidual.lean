/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.HeatResidualComposition
import DifferentialGeometry.Analysis.Calculus.SmoothTransition

/-! # A smooth absolute-value inequality for the actual heat residual -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smooth convex approximations to absolute value satisfy Kato's
heat-residual inequality. No heat equation or metric evolution is assumed. -/
theorem heat_residual_smoothAbs_le (g : SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) {η t : ℝ} (hη : 0 < η) (x : M)
    (hu : ContMDiff I 𝓘(ℝ) 2 (u t)) (ht : DifferentiableAt ℝ (fun r => u r x) t) :
    deriv (fun r => Real.smoothAbs η (u r x)) t -
        laplacian (LeviCivita g) g (fun y => Real.smoothAbs η (u t y)) x ≤
      |deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x| := by
  have hc := Real.smoothAbs.contDiff η
  have hmono : Monotone (deriv (Real.smoothAbs η)) := monotoneOn_univ.mp
    ((Real.smoothAbs.convexOn hη).monotoneOn_deriv (fun x _ =>
      hc.differentiable (by simp) x))
  rw [heat_residual_comp g u (hc.of_le (by simp)) x hu ht]
  apply (sub_le_self _ (mul_nonneg hmono.deriv_nonneg (normGradSqFun_nonneg g (u t) x))).trans
  calc
    _ ≤ |deriv (Real.smoothAbs η) (u t x) *
        (deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x)| := le_abs_self _
    _ = |deriv (Real.smoothAbs η) (u t x)| *
        |deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x| := abs_mul _ _
    _ ≤ 1 * |deriv (fun r => u r x) t - laplacian (LeviCivita g) g (u t) x| :=
      mul_le_mul_of_nonneg_right (Real.smoothAbs.abs_deriv_le_one η _) (abs_nonneg _)
    _ = _ := one_mul _

end RicciFlow.Analysis.Parabolic
