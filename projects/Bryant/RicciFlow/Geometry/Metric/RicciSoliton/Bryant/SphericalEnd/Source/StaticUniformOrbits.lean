/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-! # Differentiation of a compact test orbit in the uniform norm

A uniform bound on the second orbit derivative controls the first-order
remainder uniformly in the physical point by two applications of the mean
value theorem. In the application both derivatives are translates of compact tests.
-/
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace BryantBlueprint.SphericalEnd

/-- Bounded second orbit derivatives justify differentiation in the sup norm. -/
theorem hasDerivAt_uniform_of_bounded_second {X : Type*} [TopologicalSpace X]
    (f v : ℝ → X →ᵇ ℝ) (w : ℝ → X → ℝ)
    (h : ∀ r x, HasDerivAt (fun a => f a x) (v r x) r)
    (h' : ∀ r x, HasDerivAt (fun a => v a x) (w r x) r)
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ r x, |w r x| ≤ C) (t : ℝ) : HasDerivAt f (v t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hz : Tendsto (fun r : ℝ => C * ‖r - t‖) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => C * ‖r - t‖) := by fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using (hc.continuousAt (x := t)).tendsto
  filter_upwards [hz.eventually_le_const hε] with r hr
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro x
  let P := fun y : ℝ => f y x - (y - t) * v t x
  have hd (y : ℝ) : HasDerivAt P (v y x - v t x) y := by
    have hlin : HasDerivAt (fun z : ℝ => (z - t) * v t x) (v t x) y := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id y).sub_const t).mul_const (v t x)
    exact (h y x).sub hlin
  have hv (y : ℝ) : ‖v y x - v t x‖ ≤ C * ‖y - t‖ :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (h' u x).hasDerivWithinAt) (fun u _ => hw u x) (mem_univ t) (mem_univ y)
  have hb (y : ℝ) (hy : y ∈ uIcc t r) : ‖v y x - v t x‖ ≤ ε :=
    (hv y).trans ((mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hC).trans hr)
  have H := (convex_uIcc (𝕜 := ℝ) t r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  change ‖f r x - f t x - (r - t) * v t x‖ ≤ _
  convert H using 2
  dsimp [P]
  ring

end BryantBlueprint.SphericalEnd
