/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.DilationLaws
import Mathlib.Topology.Path

/-! Radial unit-interval geodesics from the quadratic cone distance law. -/

noncomputable section

open Set
open scoped unitInterval

namespace Metric.ConeDilations

variable {X : Type*} [MetricSpace X] {p : X} (P : ConeDilations p)

/-- Evaluation along the radial interval includes the cone tip at parameter zero. -/
def radialEval (x : X) (s : unitInterval) : X := if h : 0 < (s : ℝ) then P.dilate s h x else p

theorem dist_radialEval (x : X) (s t : unitInterval) :
    dist (P.radialEval x s) (P.radialEval x t) = dist s t * dist p x := by
  change _ = |(s : ℝ) - t| * dist p x
  by_cases hs : 0 < (s : ℝ) <;> by_cases ht : 0 < (t : ℝ)
  · simp only [radialEval, dite_eq_left hs, dite_eq_left ht]
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp
    rw [P.dist_sq_dilates, mul_pow, sq_abs, dist_self, dist_comm p x]
    ring
  · have he : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property.1
    simp [radialEval, hs, he, P.dist_dilate_center, abs_of_pos hs, dist_comm p x]
  · have he : (s : ℝ) = 0 := le_antisymm (le_of_not_gt hs) s.property.1
    rw [radialEval, dite_eq_right hs, radialEval, dite_eq_left ht, dist_comm p (P.dilate _ _ _),
      P.dist_dilate_center, he, zero_sub, abs_neg, abs_of_pos ht, dist_comm p x]
  · have he : (t : ℝ) = 0 := le_antisymm (le_of_not_gt ht) t.property.1
    have he' : (s : ℝ) = 0 := le_antisymm (le_of_not_gt hs) s.property.1
    simp [radialEval, he, he']

/-- All cone points are joined to the vertex by radial minimizing geodesics. -/
def radialPath (x : X) : Path p x where
  toFun := P.radialEval x
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := nndist p x) fun s t => by
      rw [P.dist_radialEval, mul_comm]; rfl).continuous
  source' := by simp [radialEval]
  target' := by simp [radialEval, P.dilate_one]

theorem dist_radialPath (x : X) (s t : unitInterval) :
    dist (P.radialPath x s) (P.radialPath x t) = dist s t * dist p x :=
  P.dist_radialEval x s t

end Metric.ConeDilations
