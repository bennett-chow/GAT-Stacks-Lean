/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Estimates for smoothing a metric approximation

The two tests on a tangent ball need no regularity of the measured function.
The fiber estimate uses only distances. The periodic example is on the real line.
-/

noncomputable section

namespace RicciFlow.Fibration

/-- A lifted projection with a rapidly varying error. -/
def ripple (k t : ℝ) : ℝ := t + 2 / k * Real.sin (k * t)

/-- The lifted map stays uniformly near the projection. -/
theorem ripple_error (k t : ℝ) (hk : 0 < k) : |ripple k t - t| ≤ 2 / k := by
  simp only [ripple, add_sub_cancel_left, abs_mul, abs_of_pos (show 0 < 2 / k by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- Center two samples half a period apart. Their mean is exactly the projection. -/
theorem ripple_mean (k t : ℝ) (hk : 0 < k) :
    (ripple k (t - Real.pi / (2 * k)) + ripple k (t + Real.pi / (2 * k))) / 2 = t := by
  have hp : k * (Real.pi / (2 * k)) = Real.pi / 2 := by field_simp
  rw [ripple, ripple, mul_sub, mul_add, hp, Real.sin_sub, Real.sin_add, Real.cos_pi_div_two]
  ring

/-- Test the same upper and lower linear supports in the opposite direction.
The measured function need not be odd or continuous. -/
theorem opposite_supports {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L U : E →ₗ[ℝ] ℝ) (g : E → ℝ) (r a : ℝ)
    (lo : ∀ v, ‖v‖ ≤ r → L v - a ≤ g v) (hi : ∀ v, ‖v‖ ≤ r → g v ≤ U v + a)
    (v : E) (hv : ‖v‖ ≤ r) : |g v - L v| ≤ 3 * a := by
  have hn : ‖-v‖ ≤ r := by rwa [norm_neg]
  have h₁ := lo (-v) hn
  have h₂ := hi (-v) hn
  rw [map_neg] at h₁ h₂
  exact abs_le.mpr (by constructor <;> linarith [lo v hv, hi v hv])

/-- Ambient distance along a common level of a map close to an approximation. -/
theorem fiber_dist {X Y : Type*} [MetricSpace X] [MetricSpace Y] (h f : X → Y)
    (δ b : ℝ) (distortion : ∀ x z, dist x z ≤ dist (h x) (h z) + δ)
    (close : ∀ x, dist (h x) (f x) ≤ b)
    (x z : X) (same : f x = f z) : dist x z ≤ 2 * b + δ := by
  have tri := dist_triangle (h x) (f x) (h z)
  rw [same, dist_comm (f z)] at tri
  have near := close x
  rw [same] at near
  linarith [distortion x z, close z]

/-- The scalar Gauss equation for an orthonormal pair with a vector-valued
second fundamental form. The three entries are the two diagonal values and
the mixed value, respectively. -/
theorem gauss_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) (K B : ℝ) (hk : |K| ≤ 1) (ha : ‖a‖ ≤ B)
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) :
    |K + inner ℝ a b - ‖c‖ ^ 2| ≤ 1 + 2 * B ^ 2 := by
  have hab : |inner ℝ a b| ≤ B * B :=
    (abs_real_inner_le_norm a b).trans
      (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  have hcc := mul_le_mul hc hc (norm_nonneg _) ((norm_nonneg _).trans hc)
  obtain ⟨hk₁, hk₂⟩ := abs_le.mp hk
  obtain ⟨h₁, h₂⟩ := abs_le.mp hab
  exact abs_le.mpr (by constructor <;> nlinarith [sq_nonneg ‖c‖])

end RicciFlow.Fibration
