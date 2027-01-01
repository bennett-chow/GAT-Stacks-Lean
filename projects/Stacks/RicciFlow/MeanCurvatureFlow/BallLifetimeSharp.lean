/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The shrinking round sphere attains the enclosing-ball and lifetime bounds

Source: ricciflow.org, `/threetheorems/mean-curvature-flow/heat-balls/` (the result).

Let `m ≥ 1`, `R ≥ 0`, and let `S = Sᵐ ⊂ ℝᵐ⁺¹` be the unit sphere. The shrinking round spheres
are `F(t, x) = r(t) x` for `x ∈ S`, with radius `r(t) = √(R² - 2mt)`, on the time interval
`[0, R²/(2m))`. Their velocity is
`V(t, x) = ∂ₜF(t, x) = r'(t) x = -(m / r(t)) x`, because `r r' = -m`.
The mean curvature vector of the round sphere of radius `r` in `ℝᵐ⁺¹` is `H = -m F / |F|²`
(each of the `m` principal curvatures is `1/r`, and `H` points to the centre), and
`-m F / |F|² = -(m / r) x`, so `V = H`: these spheres move by mean curvature.

In the notation of `RicciFlow.MeanCurvatureFlow.BallMaximum` take the centre `p = 0`, the
start time `a = 0` and the end time `b = R²/(2m)`.

* `sq_dist_add_eq`: `|F(t, x) - 0|² + 2m(t - 0) = r(t)² + 2mt = R²` for all `t ∈ [0, b)`:
  equality holds in `BallMaximum.sq_dist_add_le`.
* `inner_add_eq_zero`: `⟨F - 0, V⟩ + m = r · (-(m/r)) + m = 0` at every point, so the
  hypothesis `hmax` of `BallMaximum` holds, with equality.
* `velocity_eq_meanCurvature`: `V = -m F / |F|²`, the mean curvature vector.
* `lifetime_le_attained`: every hypothesis of `BallMaximum.lifetime_le` holds with
  `a = 0`, `b = R²/(2m)` and `p = 0`. So the bound `b - a ≤ R²/(2m)` is attained, and the
  lifetime bound for mean curvature flow inside `B̄_R(p)` cannot be improved.
-/

open Set

namespace RicciFlow.MeanCurvatureFlow.BallLifetimeSharp

/-- On the time interval `[0, R²/(2m))` the squared radius `R² - 2mt` is positive. If `m = 0`
the interval is empty, since `R²/0 = 0` in Lean. -/
theorem sub_pos_of_mem_Ico {m : ℕ} {R t : ℝ} (ht : t ∈ Ico (0 : ℝ) (R ^ 2 / (2 * m))) :
    0 < R ^ 2 - 2 * m * t := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have := ht.1.trans_lt ht.2
    simp at this
  · have hm' : (0 : ℝ) < 2 * m := by positivity
    have := (lt_div_iff₀ hm').1 ht.2
    linarith

/-- **Equality in the enclosing-ball inequality.** For the shrinking round sphere
`F(t, x) = √(R² - 2mt) x` on the unit sphere `x ∈ Sᵐ`, the quantity
`|F(t, x) - 0|² + 2m(t - 0)` of `BallMaximum.sq_dist_add_le` equals `R²` for every
`t ∈ [0, R²/(2m))`: the radius squared `R² - 2mt` and the clock `2mt` add up to `R²`. -/
theorem sq_dist_add_eq {m : ℕ} {R : ℝ}
    {F : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      EuclideanSpace ℝ (Fin (m + 1))}
    (hF : ∀ t x, F t x = √(R ^ 2 - 2 * m * t) • (x : EuclideanSpace ℝ (Fin (m + 1)))) :
    ∀ t ∈ Set.Ico (0 : ℝ) (R ^ 2 / (2 * m)), ∀ x,
      ‖F t x - 0‖ ^ 2 + 2 * m * (t - 0) = R ^ 2 := by
  intro t ht x
  have hpos := sub_pos_of_mem_Ico ht
  rw [hF, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    norm_eq_of_mem_sphere, mul_one, Real.sq_sqrt hpos.le]
  ring

/-- **Equality in the maximum-point inequality.** For the shrinking round sphere
`F(t, x) = √(R² - 2mt) x` with velocity `V(t, x) = -(m / √(R² - 2mt)) x`, the quantity
`⟨F - 0, V⟩ + m` of hypothesis `hmax` in `BallMaximum` vanishes at every point and every
`t ∈ [0, R²/(2m))`: it is `r · (-(m/r)) |x|² + m` with `r = √(R² - 2mt) > 0` and `|x| = 1`. -/
theorem inner_add_eq_zero {m : ℕ} {R : ℝ}
    {F V : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      EuclideanSpace ℝ (Fin (m + 1))}
    (hF : ∀ t x, F t x = √(R ^ 2 - 2 * m * t) • (x : EuclideanSpace ℝ (Fin (m + 1))))
    (hV : ∀ t x, V t x =
      -((m : ℝ) / √(R ^ 2 - 2 * m * t)) • (x : EuclideanSpace ℝ (Fin (m + 1)))) :
    ∀ t ∈ Set.Ico (0 : ℝ) (R ^ 2 / (2 * m)), ∀ x, inner ℝ (F t x - 0) (V t x) + m = 0 := by
  intro t ht x
  have hr : √(R ^ 2 - 2 * m * t) ≠ 0 := (Real.sqrt_pos.2 (sub_pos_of_mem_Ico ht)).ne'
  rw [hF, hV, sub_zero, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  field_simp
  ring

/-- **The velocity is the mean curvature vector.** For the shrinking round sphere
`F(t, x) = √(R² - 2mt) x` with velocity `V(t, x) = -(m / √(R² - 2mt)) x`, we have
`V = -m F / |F|²` for `t ∈ [0, R²/(2m))`. The right side is the mean curvature vector of the
round sphere of radius `|F| = √(R² - 2mt)` in `ℝᵐ⁺¹` (trace of the second fundamental form,
pointing to the centre), so the family moves by mean curvature. -/
theorem velocity_eq_meanCurvature {m : ℕ} {R : ℝ}
    {F V : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      EuclideanSpace ℝ (Fin (m + 1))}
    (hF : ∀ t x, F t x = √(R ^ 2 - 2 * m * t) • (x : EuclideanSpace ℝ (Fin (m + 1))))
    (hV : ∀ t x, V t x =
      -((m : ℝ) / √(R ^ 2 - 2 * m * t)) • (x : EuclideanSpace ℝ (Fin (m + 1)))) :
    ∀ t ∈ Set.Ico (0 : ℝ) (R ^ 2 / (2 * m)), ∀ x, V t x = -((m : ℝ) / ‖F t x‖ ^ 2) • F t x := by
  intro t ht x
  have hpos := sub_pos_of_mem_Ico ht
  have hr : √(R ^ 2 - 2 * m * t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [hV, hF, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    norm_eq_of_mem_sphere, mul_one, smul_smul]
  congr 1
  field_simp

/-- **The lifetime bound is attained.** For the shrinking round sphere
`F(t, x) = √(R² - 2mt) x` on the unit sphere `Sᵐ ⊂ ℝᵐ⁺¹`, with velocity
`V(t, x) = -(m / √(R² - 2mt)) x`, every hypothesis of `BallMaximum.lifetime_le` other than
`0 < m` holds with centre `p = 0`, start `a = 0` and end `b = R²/(2m)`:
`F` and `V` are jointly continuous on `[0, b) × Sᵐ`, `V` is the time derivative of `F`,
`⟨F - 0, V⟩ + m ≤ 0` (in fact `= 0`, `inner_add_eq_zero`), and `F(0, ·)` lies in `B̄_R(0)`.
Hence `b - a = R²/(2m)`: the bound of `lifetime_le` is sharp.

`0 ≤ R` is used only for the initial condition `|F(0, x)| = √(R²) = |R| ≤ R`. Positivity of
`R² - 2mt` on `[0, b)` (`sub_pos_of_mem_Ico`) keeps `√(R² - 2mt)` away from `0`, which is
what makes `V` continuous and `t ↦ √(R² - 2mt)` differentiable. -/
theorem lifetime_le_attained {m : ℕ} {R : ℝ}
    {F V : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      EuclideanSpace ℝ (Fin (m + 1))}
    (hR : 0 ≤ R)
    (hF : ∀ t x, F t x = √(R ^ 2 - 2 * m * t) • (x : EuclideanSpace ℝ (Fin (m + 1))))
    (hV : ∀ t x, V t x =
      -((m : ℝ) / √(R ^ 2 - 2 * m * t)) • (x : EuclideanSpace ℝ (Fin (m + 1)))) :
    ContinuousOn (Function.uncurry F) (Set.Ico 0 (R ^ 2 / (2 * m)) ×ˢ Set.univ) ∧
    ContinuousOn (Function.uncurry V) (Set.Ico 0 (R ^ 2 / (2 * m)) ×ˢ Set.univ) ∧
    (∀ x, ∀ t ∈ Set.Ico 0 (R ^ 2 / (2 * m)),
      HasDerivWithinAt (fun s => F s x) (V t x) (Set.Ici t) t) ∧
    (∀ t ∈ Set.Ico 0 (R ^ 2 / (2 * m)), ∀ x, (∀ y, ‖F t y - 0‖ ≤ ‖F t x - 0‖) →
      inner ℝ (F t x - 0) (V t x) + m ≤ 0) ∧
    (∀ x, ‖F 0 x - 0‖ ≤ R) := by
  have hFu : Function.uncurry F = fun q => √(R ^ 2 - 2 * m * q.1) •
      (q.2 : EuclideanSpace ℝ (Fin (m + 1))) := by
    funext q
    exact hF q.1 q.2
  have hVu : Function.uncurry V = fun q => -((m : ℝ) / √(R ^ 2 - 2 * m * q.1)) •
      (q.2 : EuclideanSpace ℝ (Fin (m + 1))) := by
    funext q
    exact hV q.1 q.2
  have hr : Continuous fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      √(R ^ 2 - 2 * m * q.1) := by fun_prop
  have hx : Continuous fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 =>
      (q.2 : EuclideanSpace ℝ (Fin (m + 1))) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hFu]
    exact (hr.smul hx).continuousOn
  · rw [hVu]
    refine ((continuousOn_const.div hr.continuousOn fun q hq => ?_).neg).smul hx.continuousOn
    exact (Real.sqrt_pos.2 (sub_pos_of_mem_Ico hq.1)).ne'
  · intro x t ht
    have hpos := sub_pos_of_mem_Ico ht
    have h1 : HasDerivAt (fun s => R ^ 2 - 2 * m * s) (-(2 * (m : ℝ) * 1)) t :=
      HasDerivAt.const_sub (R ^ 2) (HasDerivAt.const_mul (2 * (m : ℝ)) (hasDerivAt_id t))
    have h2 := HasDerivAt.smul_const (HasDerivAt.sqrt h1 hpos.ne')
      (x : EuclideanSpace ℝ (Fin (m + 1)))
    have hr0 : √(R ^ 2 - 2 * m * t) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hfun : (fun s => F s x) = fun s => √(R ^ 2 - 2 * m * s) •
        (x : EuclideanSpace ℝ (Fin (m + 1))) := by
      funext s
      exact hF s x
    rw [hfun, hV]
    convert HasDerivAt.hasDerivWithinAt h2 using 2
    field_simp
  · intro t ht x _
    exact (inner_add_eq_zero hF hV t ht x).le
  · intro x
    rw [hF, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      norm_eq_of_mem_sphere, mul_one, mul_zero, sub_zero, Real.sqrt_sq hR]

end RicciFlow.MeanCurvatureFlow.BallLifetimeSharp
