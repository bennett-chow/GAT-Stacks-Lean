/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import GermExtension
import Mathlib.Analysis.Matrix.Order

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace MMPCheck

open Matrix
open scoped Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d m : ℕ}

/-- Columns of the differential of the local ambient map in a fixed frame. -/
def ambientColumns (u : Fin m → E → ℂ) (v : Fin d → E) (z : E) :
    Matrix (Fin m) (Fin d) ℂ :=
  Matrix.of fun i j => fderiv ℂ (u i) z (v j)

private theorem column_det {u : Fin m → E → ℂ} {z : E} (v : Fin d → E)
    (hu : ∀ i, AnalyticAt ℂ (u i) z) (L : Matrix (Fin d) (Fin m) ℂ) :
    AnalyticAt ℂ (fun w => (L * ambientColumns u v w).det) z := by
  simp_rw [det_apply', Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply analyticAt_const.mul
  apply Finset.analyticAt_fun_prod
  intro j _
  apply Finset.analyticAt_fun_sum
  intro i _
  apply analyticAt_const.mul
  exact ((ContinuousLinearMap.apply ℂ ℂ (v j)).analyticAt _).comp (hu i).fderiv

/-- One fixed complex projection suffices near the center. Choose it at a
nearby point of full rank, then apply analytic continuation on the ball. -/
theorem projected_minor {u : Fin m → E → ℂ} {x : E} (v : Fin d → E)
    (hu : ∀ᶠ z in 𝓝 x, ∀ i, AnalyticAt ℂ (u i) z)
    (hr : ∃ᶠ z in 𝓝 x, ∃ L : Matrix (Fin d) (Fin m) ℂ,
      (L * ambientColumns u v z).det ≠ 0) :
    ∃ L : Matrix (Fin d) (Fin m) ℂ, AnalyticAt ℂ (fun z => (L * ambientColumns u v z).det) x ∧
      ¬ (fun z => (L * ambientColumns u v z).det) =ᶠ[𝓝 x] (fun _ => 0) := by
  obtain ⟨r, pr, h⟩ := Metric.nhds_basis_ball.mem_iff.mp hu
  obtain ⟨y, ⟨L, hL⟩, hy⟩ := (hr.and_eventually
    (eventually_mem_set.mpr (Metric.ball_mem_nhds x pr))).exists
  have hx := Metric.mem_ball_self pr (x := x)
  have hA : AnalyticOnNhd ℂ (fun z => (L * ambientColumns u v z).det) (Metric.ball x r) :=
    fun _ hz => column_det v (h hz) L
  refine ⟨L, hA x hx, fun he => hL ?_⟩
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball x r).isPreconnected hx he hy

end MMPCheck
end
