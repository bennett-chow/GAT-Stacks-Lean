/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RadialProfile
import RicciFlow.Geometry.Operator.CriticalHessian

/-! # Actual intrinsic Hessians at Euclidean critical points -/

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open Manifold DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Operator
open Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem hessFun_eq_fderiv_fderiv_of_critical
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : E} (hcrit : fderiv ℝ f x = 0) (v w : E) :
    hessFun g f x v w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hm : mvfderiv 𝓘(ℝ, E) f x = 0 := by
    ext a
    unfold mvfderiv
    rw [mfderiv_eq_fderiv, hcrit]
    rfl
  rw [hessFun_eq_abstract g hf.contMDiff x v w]
  have h := abstractHessian_eq_centered_chart_of_critical g hf.contMDiff hm v w
  have hs : DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := 𝓘(ℝ, E)) x f = f := by
    funext y
    simp [DifferentialGeometry.Tensor.Coordinates.scalarOnE]
  have ht (a : E) : centeredChartTangentEquiv (I := 𝓘(ℝ, E)) x a = a :=
    centeredChartTangentEquiv_apply (I := 𝓘(ℝ, E)) x a
  rw [hs, ht, ht, extChartAt_model_space_eq_id] at h
  exact h

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- At the origin, the intrinsic Hessian of a squared-norm profile uses the
ambient inner product for every smooth metric. No normalization of that metric
or of the potential's additive constant is required. -/
theorem hessFun_comp_norm_sq_zero (g : SmoothRiemannianMetric 𝓘(ℝ, F) F)
    {B : ℝ → ℝ} (hB : ContDiff ℝ ∞ B) (v w : F) :
    hessFun g (fun y : F => B (‖y‖ ^ 2)) 0 v w = 2 * deriv B 0 * ⟪v, w⟫_ℝ := by
  have hf : ContDiff ℝ ∞ (fun y : F => B (‖y‖ ^ 2)) :=
    hB.comp (contDiff_norm_sq ℝ (E := F))
  have hc : fderiv ℝ (fun y : F => B (‖y‖ ^ 2)) 0 = 0 := by
    rw [fderiv_comp_norm_sq (0 : F) (hB.differentiable (by simp) _)]
    simp
  rw [hessFun_eq_fderiv_fderiv_of_critical g hf hc v w,
    fderiv_fderiv_comp_norm_sq_zero (hB.of_le (by simp))]
  rfl

end DifferentialGeometry.Geometry.Operator
