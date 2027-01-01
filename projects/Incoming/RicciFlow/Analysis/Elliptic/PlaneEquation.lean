/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.DiskAxes
import Mathlib.Tactic.Ring

/-! # Applying the disk operator to a local scalar equation -/

open Filter
open scoped Topology ContDiff

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}

private theorem partial_scaled_difference (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (u : E) : partialAlong u (c • (f - g)) =
      c • (partialAlong u f - partialAlong u g) := by
  funext x
  have h : DifferentiableAt ℝ (f - g) x := (hf.sub hg).differentiable (by simp) x
  unfold partialAlong
  rw [fderiv_const_smul h, fderiv_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x)]
  rfl

/-- Linearity in the form needed for a change of background potential. -/
theorem planeLaplacian_scaled_difference (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (u v x : E) :
    planeLaplacian u v (c • (f - g)) x =
      c * (planeLaplacian u v f x - planeLaplacian u v g x) := by
  have step (w : E) : partialAlong w (partialAlong w (c • (f - g))) =
      c • (partialAlong w (partialAlong w f) - partialAlong w (partialAlong w g)) := by
    rw [partial_scaled_difference hf hg]
    exact partial_scaled_difference
      ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) c w
  unfold planeLaplacian
  rw [step, step]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The scalar equation is needed only as a germ. Its left hand side
can be defined by a logarithm which is singular outside the chart. -/
theorem axisSum_of_equation {A : E → ℝ} {c : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : A =ᶠ[𝓝 0] (fun x => c * (f x - g x))) (u v : E) :
    axisSum u v A = c * (planeLaplacian u v f 0 - planeLaplacian u v g 0) := by
  have axes (w : E) : (fun t : ℝ => A (t • w)) =ᶠ[𝓝 0]
      (fun t : ℝ => (c • (f - g)) (t • w)) := by
    have ht : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      simpa using! (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • w)).tendsto 0
    exact he.comp_tendsto ht
  have smooth : ContDiff ℝ ∞ (c • (f - g)) := (hf.sub hg).const_smul c
  rw [axisSum_congr (f := A) (g := c • (f - g)) (axes u) (axes v),
    axisSum_smooth smooth, planeLaplacian_scaled_difference hf hg]

end Real
