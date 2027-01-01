/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Curvature of the upper half-plane, its inversion, and the area law on a closed surface

Source page: `complex-geometry/kahler-geometry/riemann-surfaces.html` ("Metrics, curvature and
area on a Riemann surface"), the items `#gaussian-curvature`, `#half-plane-inversion-answer` and
`#area-from-gauss-bonnet` (with the displayed law `#surface-area-law`).

**Curvature.** In a holomorphic chart `z = x + iy` a Hermitian metric is `a (dx² + dy²)` with
`a > 0`, and its Gaussian curvature is `K = -(1/(2a)) Δ₀ log a`, where `Δ₀ = ∂²/∂x² + ∂²/∂y²`
(`gaussCurv`, `lap0`; the formula is the page's definition here, its derivation from
`ρ = Kω = -dd^c log a` is not proved). For the upper half-plane density `a = y⁻²`, the function
`log a = -2 log y` has `Δ₀ log a = 2/y²` (`lap_log_halfPlane`), so `K = -1`
(`gaussCurv_halfPlane`).

**Inversion.** For `w = -1/z`, `Im w = Im z / |z|²` (`im_neg_inv`, valid for every `z`; both sides
vanish at `z = 0`) and `|dw/dz|² = |z|⁻⁴`. Hence, for `Im z > 0`,
`|dw/dz|² / (Im w)² = 1 / (Im z)²` (`inversion_density`): the factors `|z|⁻⁴` cancel, so the
pullback of the metric `|dw|²/(Im w)²` is `|dz|²/(Im z)²` and the inversion is an isometry.

**Area law.** On a closed surface of genus `g`, Gauss–Bonnet gives `∫ K ω = 2π(2 - 2g)`, and the
flow `∂_t ω = -2ρ` then gives `A'(t) = -4π(2 - 2g)`. Taking this rate as the hypothesis (Gauss–
Bonnet and the flow are not proved here), `A(t) = A(0) - 4π(2 - 2g) t` (`area_law`). For
`A(0) > 0` and `t ≥ 0` the area stays positive exactly when either `g ≥ 1`, or `g = 0` and
`t < A(0)/(8π)` (`area_pos_iff`): the sphere loses area at rate `8π`, a torus keeps it, and higher
genus expands. The identification of positive area with the Kähler class and the maximal-time
theorem are not proved here.
-/

namespace RicciFlow.Complex.HalfPlaneCurvature

/-- The flat Laplacian `Δ₀ f = ∂²f/∂x² + ∂²f/∂y²` of a function of the chart coordinates
`(x, y)`, computed with iterated one-variable derivatives. -/
noncomputable def lap0 (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (deriv fun s => f s y) x + deriv (deriv fun t => f x t) y

/-- The Gaussian curvature `K = -(1/(2a)) Δ₀ log a` of the conformal metric `a (dx² + dy²)`
(page item `#gaussian-curvature`). -/
noncomputable def gaussCurv (a : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(1 / (2 * a x y)) * lap0 (fun s t => Real.log (a s t)) x y

/-- `log ((t²)⁻¹) = -2 log t` for every real `t` (Lean's `Real.log` is `log |t|`, and `0` at `0`).
-/
lemma log_inv_sq (t : ℝ) : Real.log ((t ^ 2)⁻¹) = -(2 * Real.log t) := by
  rw [Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- For the half-plane density `a = y⁻²`, `Δ₀ log a = 2/y²`: the `x`-derivatives vanish, and
`∂_y² (-2 log y) = 2/y²`. -/
theorem lap_log_halfPlane : ∀ x y : ℝ, 0 < y →
    lap0 (fun _ t => Real.log ((t ^ 2)⁻¹)) x y = 2 / y ^ 2 := by
  intro x y _hy
  have h1 : (fun t : ℝ => Real.log ((t ^ 2)⁻¹)) = fun t => -(2 * Real.log t) :=
    funext log_inv_sq
  have h2 : deriv (fun t : ℝ => -(2 * Real.log t)) = fun t => -(2 * t⁻¹) := by
    funext t
    simp [Real.deriv_log]
  have h3 : deriv (fun t : ℝ => -(2 * t⁻¹)) y = 2 / y ^ 2 := by
    simp [deriv_inv]
    ring
  unfold lap0
  simp only [deriv_const', zero_add, h1, h2, h3]

/-- **The upper half-plane has curvature `-1`.** For `a = y⁻²` and `y > 0`,
`K = -(1/(2a)) Δ₀ log a = -(y²/2) (2/y²) = -1`. -/
theorem gaussCurv_halfPlane : ∀ x y : ℝ, 0 < y →
    gaussCurv (fun _ t => (t ^ 2)⁻¹) x y = -1 := by
  intro x y hy
  unfold gaussCurv
  rw [lap_log_halfPlane x y hy]
  have : y ≠ 0 := hy.ne'
  field_simp

/-- `Im(-1/z) = Im z / |z|²` (for every `z`; both sides are `0` at `z = 0`). -/
theorem im_neg_inv : ∀ z : ℂ, (-z⁻¹).im = z.im / Complex.normSq z := by
  intro z
  simp [Complex.inv_im, neg_div]

/-- **Inversion is an isometry of the half-plane metric.** For `Im z > 0` and `w = -1/z`,
`|dw/dz|² / (Im w)² = 1/(Im z)²`: `|dw/dz|² = |z|⁻⁴` and `(Im w)² = (Im z)²/|z|⁴`. -/
theorem inversion_density : ∀ z : ℂ, 0 < z.im →
    ‖deriv (fun u : ℂ => -u⁻¹) z‖ ^ 2 / (-z⁻¹).im ^ 2 = 1 / z.im ^ 2 := by
  intro z hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hd : deriv (fun u : ℂ => -u⁻¹) z = (z ^ 2)⁻¹ := by
    rw [deriv.fun_neg, deriv_inv]
    simp
  rw [hd, im_neg_inv, norm_inv, norm_pow, ← Complex.normSq_eq_norm_sq] at *
  have hy : z.im ≠ 0 := hz.ne'
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz0).ne'
  field_simp

/-- **Area law.** If the area has constant rate `A' = -4π(2 - 2g)` (Gauss–Bonnet under the flow
`∂_t ω = -2ρ`, taken as the hypothesis), then `A(t) = A(0) - 4π(2 - 2g) t`. -/
theorem area_law : ∀ (A : ℝ → ℝ) (g : ℕ),
    (∀ t, HasDerivAt A (-4 * Real.pi * (2 - 2 * (g : ℝ))) t) →
    ∀ t, A t = A 0 - 4 * Real.pi * (2 - 2 * (g : ℝ)) * t := by
  intro A g hA t
  set c := -4 * Real.pi * (2 - 2 * (g : ℝ))
  have hB : ∀ s, HasDerivAt (fun s => A s - c * s) 0 s := by
    intro s
    have h := (hA s).sub ((hasDerivAt_id' s).const_mul c)
    convert h using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hB s).differentiableAt) (fun s => (hB s).deriv) t 0
  simp only [mul_zero, sub_zero] at hconst
  linarith

/-- **When the area stays positive.** For `A(0) > 0` and `t ≥ 0`,
`A(0) - 4π(2 - 2g) t > 0` holds exactly when `g ≠ 0` or `t < A(0)/(8π)`: only the sphere
(`g = 0`, rate `8π`) runs out of area. -/
theorem area_pos_iff : ∀ (A₀ : ℝ) (g : ℕ), 0 < A₀ → ∀ t : ℝ, 0 ≤ t →
    (0 < A₀ - 4 * Real.pi * (2 - 2 * (g : ℝ)) * t ↔ (g = 0 → t < A₀ / (8 * Real.pi))) := by
  intro A₀ g hA t ht
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp only [Nat.cast_zero, mul_zero, sub_zero, forall_const]
    rw [lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have : 0 ≤ 4 * Real.pi * (2 * (g : ℝ) - 2) * t := by
      apply mul_nonneg _ ht; apply mul_nonneg (by positivity); linarith
    constructor
    · intro _ h; omega
    · intro _; nlinarith

end RicciFlow.Complex.HalfPlaneCurvature
