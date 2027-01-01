/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs

/-! # Heat residual of a difference with a linear time correction -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A spatially constant correction linear in backward time changes the
heat residual by its constant time slope. In Bamler III this correction
is the difference of the two Nash entropy anchors. -/
theorem heat_residual_sub_linear_time
    (g : SmoothRiemannianMetric I M) (F G : ℝ → M → ℝ) {t : ℝ} {x : M}
    (hF : ContMDiff I 𝓘(ℝ) ∞ (F t)) (hG : ContMDiff I 𝓘(ℝ) ∞ (G t))
    (hFt : DifferentiableAt ℝ (fun r => F r x) t)
    (hGt : DifferentiableAt ℝ (fun r => G r x) t) (T c : ℝ) :
    deriv (fun r => F r x - G r x - c * (T - r)) t -
      laplacian (LeviCivita g) g (fun y => F t y - G t y - c * (T - t)) x =
    (deriv (fun r => F r x) t - laplacian (LeviCivita g) g (F t) x) -
      (deriv (fun r => G r x) t - laplacian (LeviCivita g) g (G t) x) + c := by
  have hc : HasDerivAt (fun r : ℝ => c * (T - r)) (-c) t := by
    simpa only [id_eq, mul_neg, mul_one] using ((hasDerivAt_id t).const_sub T).const_mul c
  have hFG : ContMDiff I 𝓘(ℝ) ∞ (fun y => F t y - G t y) := hF.sub hG
  have hFGt : DifferentiableAt ℝ (fun r => F r x - G r x) t := hFt.sub hGt
  rw [deriv_fun_sub hFGt hc.differentiableAt,
    deriv_fun_sub hFt hGt, hc.deriv,
    laplacian_sub_const (LeviCivita g) g (c * (T - t))
      (fun y => hFG.mdifferentiableAt (by simp)) x,
    laplacian_sub (LeviCivita g) g
      (fun y => hF.mdifferentiableAt (by simp)) (fun y => hG.mdifferentiableAt (by simp))
      (gradientFun_mdiffAt g hF x) (gradientFun_mdiffAt g hG x)]
  ring

end RicciFlow.Analysis.Parabolic
