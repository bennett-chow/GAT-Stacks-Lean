/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Explicit steps of the rigidity case of the Li–Yau estimate

Source: *Rigidity in the Li–Yau estimate*, Geometric Analysis, Harmonic Functions,
`geometric-analysis/harmonic-functions/gaussian.html` (items `#proof` with its figure
`#deficit`, `#propagate`, `#space`, `#center`, `#moving`). Let `Mⁿ` be a complete, connected
manifold without boundary, with `n ≥ 1` and `Ric ≥ 0`, and let `u > 0` solve the heat equation
smoothly for `0 < t ≤ T`. The lesson (`#theorem`) shows: if `Δ log u = -n/(2t₀)`, the sharp
Li–Yau bound, holds at one point `x₀` at one time `0 < t₀ ≤ T`, then `M` is Euclidean, and up to
the time `t₀` of contact `u` is a positive constant multiple of the Euclidean heat kernel
centered at one fixed point. Connectedness matters: on a disjoint union, equality on one
component says nothing about the other. This file
proves the explicit calculations of that argument. The geometric steps themselves (the
Bochner formula, the strong maximum principle, the absence of cut points and the
identification of the manifold with `ℝⁿ`) are **not proved here**.

* `#proof` (figure `#deficit`): with `Q = -Δ log u` and deficit `D = n/2 - tQ`, the two
  terms of `𝓛D` without curvature or trace-free Hessian satisfy `-Q + 2tQ²/n = -(2Q/n) D`
  (`deficit_identity`).
* `#propagate`: for the cubic bump `ψ = e^{-Aτ} h³` inside the ball `h > 0`, the operator
  `ψ_t - Δψ + X·∇ψ + cψ`, divided by `e^{-Aτ} h`, equals
  `3h(h_t - Δh + X·∇h) - 6|∇h|² + (c - A)h²` (`bump_operator_div`). The scalar function
  `s ↦ max{s,0}³` has derivative `3 max{s,0}²`, second derivative `6 max{s,0}` and is `C²`
  (`hasDerivAt_cube_pos_part`, `hasDerivAt_three_sq_pos_part`, `contDiff_cube_pos_part`).
* `#space`: a function `g` on `[0, r]` with `g'' = 1` (the restriction of `b = -2tf` to a
  unit-speed geodesic) satisfies `g r = g 0 + g'(0) r + r²/2`, hence
  `g r ≥ g 0 - |g'(0)| r + r²/2`, and `g r = g 0 + r²/2` when `g'(0) = 0`
  (`geodesic_quadratic`, `geodesic_lower_bound`, `geodesic_from_critical`). In one variable,
  `(r²/2)'' = r'² + r r''`, so `(r²/2)'' = 1` gives `r'² + r r'' = 1`, the one-variable form of
  `dr ⊗ dr + r ∇²r = g` (`hasDerivAt_half_sq`, `hasDerivAt_mul_deriv`, `dist_hessian_identity`).
* `#center`: in `ℝⁿ`, `a(t) = z/(2t)` and `c(t) = C - (n/2) log t - |z|²/(4t)` solve
  `a' = -a/t` and `c' = -n/(2t) + |a|²` for `t ≠ 0`, and the completed square
  `-|x|²/(4t) + a(t)·x + c(t) = -|x - z|²/(4t) + C - (n/2) log t` exponentiates for `t > 0` to
  `e^C t^{-n/2} e^{-|x-z|²/(4t)}`.
* `#moving`: let `u(x,t) = B(t) exp(-|x - p(t)|²/(4t))`, with `B` and `p` differentiable at a
  time `t ≠ 0` and `B(t) ≠ 0`. The time derivative of `u` is
  `u (B'/B + |x-p|²/(4t²) + ⟨x-p, p'⟩/(2t))`, and the Euclidean Laplacian (sum of the second
  derivatives along the coordinate lines) is `u (-n/(2t) + |x-p|²/(4t²))`. If `u` solves the
  heat equation at every `x` at this one time `t`, then `p'(t) = 0` and
  `B'(t)/B(t) = -n/(2t)` (`heat_rules_out_moving_center`). This is a statement at one time.
  For example, `p(s) = (s - 1)² w` with `w ≠ 0` and `B(s) = exp(-n(s - 1)/2)` satisfy the heat
  equation at every `x` at `s = 1`, yet `p(2) = w ≠ 0 = p(1)`. A fixed center follows by
  applying the result at every time of the interval.

The heat-kernel interpretation is for `t > 0`. Most statements with `1/t` or `log t` assume
`t ≠ 0` or `t > 0`, but two allow every real `t`: `center_complete_square` and
`moving_laplacian` are identities for all `t`. At `t = 0`, Lean's conventions `0⁻¹ = 0` and
`Real.log 0 = 0` reduce the first to `C = C`, and the second to the zero Laplacian of the
spatially constant function `x ↦ b`. These degenerate cases are not used.
-/

namespace RicciFlow.Analysis.LiYauEqualityGaussian

/-! ### The deficit (`#deficit` in `#proof`) -/

/-- **Deficit identity.** Write `Q = -Δ log u` and `D = n/2 - tQ` for the Li–Yau deficit.
The two terms of `𝓛D` that contain neither curvature nor the trace-free Hessian are
`-Q + 2tQ²/n`; they equal `-(2Q/n) D`. Only `n ≠ 0` is used (to cancel `n/n`). -/
theorem deficit_identity (n t Q : ℝ) (hn : n ≠ 0) :
    -Q + 2 * t * Q ^ 2 / n = -(2 * Q / n) * (n / 2 - t * Q) := by
  linear_combination Q * mul_inv_cancel₀ hn

/-! ### The cubic bump (`#propagate`) -/

/-- **The operator on the cubic bump, inside the ball.** Let `h = a² - |x - z(t)|²` and, at a
point where `h ≠ 0` (inside the ball `h > 0`), let `ht, lap, gradDot, grad2` be the values of
`h_t`, `Δh`, `X·∇h` and `|∇h|²`. For `ψ = e^{-Aτ} h³` the chain rule gives
`ψ_t = e^{-Aτ}(3h² h_t - A h³)`, `Δψ = e^{-Aτ}(3h² Δh + 6h|∇h|²)` and
`X·∇ψ = e^{-Aτ} 3h² X·∇h`. Then `(ψ_t - Δψ + X·∇ψ + cψ)/(e^{-Aτ} h)` equals
`3h(h_t - Δh + X·∇h) - 6|∇h|² + (c - A)h²`. The hypothesis `h ≠ 0` is used to divide by `h`. -/
theorem bump_operator_div (h ht lap gradDot grad2 c A τ : ℝ) (hh : h ≠ 0) :
    (Real.exp (-A * τ) * (3 * h ^ 2 * ht - A * h ^ 3)
        - Real.exp (-A * τ) * (3 * h ^ 2 * lap + 6 * h * grad2)
        + Real.exp (-A * τ) * (3 * h ^ 2 * gradDot) + c * (Real.exp (-A * τ) * h ^ 3))
      / (Real.exp (-A * τ) * h)
      = 3 * h * (ht - lap + gradDot) - 6 * grad2 + (c - A) * h ^ 2 := by
  have he : Real.exp (-A * τ) ≠ 0 := (Real.exp_pos _).ne'
  rw [div_eq_iff (mul_ne_zero he hh)]
  ring

/-- The derivative of `s ↦ max{s,0}^(k+1)` is `(k+1) max{s,0}^k` when `k ≥ 1`, at every `s`,
including the corner `s = 0`. The hypothesis `k ≥ 1` makes the value `0` at the corner.
(For `k = 0`, `max{s,0}` has no derivative at `0`; not proved here.) -/
theorem hasDerivAt_pos_part_pow (k : ℕ) (hk : 1 ≤ k) (s : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ (k + 1)) (((k : ℝ) + 1) * max s 0 ^ k) s := by
  have hk0 : k ≠ 0 := by omega
  have hpow : ∀ y : ℝ, HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k : ℝ) + 1) * y ^ k) y := by
    intro y
    have h := hasDerivAt_pow (k + 1) y
    rw [Nat.add_sub_cancel] at h
    exact h.congr_deriv (by push_cast; ring)
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun s : ℝ => max s 0 ^ (k + 1)) =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with y hy
      rw [max_eq_right (le_of_lt hy), zero_pow (Nat.add_one_ne_zero k)]
    rw [max_eq_right hs.le, zero_pow hk0, mul_zero]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · have hval : ((k : ℝ) + 1) * max (0 : ℝ) 0 ^ k = 0 := by
      rw [max_self, zero_pow hk0, mul_zero]
    rw [hval, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt (s := Set.Iic 0)).congr
        (fun y hy => ?_) ?_
      · show max y 0 ^ (k + 1) = 0
        rw [max_eq_right (Set.mem_Iic.mp hy), zero_pow (Nat.add_one_ne_zero k)]
      · show max (0 : ℝ) 0 ^ (k + 1) = 0
        rw [max_self, zero_pow (Nat.add_one_ne_zero k)]
    · have h := (hpow 0).hasDerivWithinAt (s := Set.Ici 0)
      rw [zero_pow hk0, mul_zero] at h
      exact h.congr (fun y hy => by
        show max y 0 ^ (k + 1) = y ^ (k + 1)
        rw [max_eq_left (Set.mem_Ici.mp hy)]) (by
        show max (0 : ℝ) 0 ^ (k + 1) = 0 ^ (k + 1)
        rw [max_self])
  · have hev : (fun s : ℝ => max s 0 ^ (k + 1)) =ᶠ[nhds s] fun s => s ^ (k + 1) := by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [max_eq_left (le_of_lt hy)]
    rw [max_eq_left hs.le]
    exact (hpow s).congr_of_eventuallyEq hev

/-- The cube of the positive part, `s ↦ max{s,0}³`, has derivative `3 max{s,0}²` at every
`s`. -/
theorem hasDerivAt_cube_pos_part (s : ℝ) :
    HasDerivAt (fun s : ℝ => max s 0 ^ 3) (3 * max s 0 ^ 2) s := by
  exact (hasDerivAt_pos_part_pow 2 (by norm_num) s).congr_deriv (by norm_num)

/-- The function `s ↦ 3 max{s,0}²` has derivative `6 max{s,0}` at every `s`; so the second
derivative of `max{s,0}³` is `6 max{s,0}`, which is continuous. -/
theorem hasDerivAt_three_sq_pos_part (s : ℝ) :
    HasDerivAt (fun s : ℝ => 3 * max s 0 ^ 2) (6 * max s 0) s := by
  have h := (hasDerivAt_pos_part_pow 1 le_rfl s).const_mul (3 : ℝ)
  exact h.congr_deriv (by push_cast; ring)

/-- **The cube makes the extension by zero `C²`.** The function `s ↦ max{s,0}³` is twice
continuously differentiable on `ℝ`. Composed with the smooth `h`, this is why
`ψ = e^{-At} max{h,0}³` may be used in the maximum principle (the composition is not proved
here). -/
theorem contDiff_cube_pos_part : ContDiff ℝ 2 (fun s : ℝ => max s 0 ^ 3) := by
  have hd : deriv (fun s : ℝ => max s 0 ^ 3) = fun s => 3 * max s 0 ^ 2 :=
    funext fun s => (hasDerivAt_cube_pos_part s).deriv
  have hd2 : deriv (fun s : ℝ => 3 * max s 0 ^ 2) = fun s => 6 * max s 0 :=
    funext fun s => (hasDerivAt_three_sq_pos_part s).deriv
  have h1 : ContDiff ℝ 1 (fun s : ℝ => 3 * max s 0 ^ 2) := by
    rw [contDiff_one_iff_deriv, hd2]
    exact ⟨fun s => (hasDerivAt_three_sq_pos_part s).differentiableAt,
      continuous_const.mul (continuous_id.max continuous_const)⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hd]
  exact ⟨fun s => (hasDerivAt_cube_pos_part s).differentiableAt, by simp, h1⟩

/-! ### The Hessian along a geodesic (`#space`) -/

/-- **`g'' = 1` integrates to a quadratic.** Let `g` be `b ∘ γ` for a unit-speed geodesic `γ`
of length `r ≥ 0`, so that `∇²b = g` gives `g'' = 1`. If `g` has derivative `g'` and `g'` has
derivative `1` at every point of `[0, r]`, then `g r = g 0 + g'(0) r + r²/2`. -/
theorem geodesic_quadratic (g g' : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ s ∈ Set.Icc 0 r, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Icc 0 r, HasDerivAt g' 1 s) :
    g r = g 0 + g' 0 * r + r ^ 2 / 2 := by
  have hφ : ∀ x ∈ Set.Icc 0 r, HasDerivAt (fun s => g' s - s) 0 x := fun x hx =>
    ((hg' x hx).sub (hasDerivAt_id x)).congr_deriv (sub_self 1)
  have hc1 := constant_of_has_deriv_right_zero (f := fun s => g' s - s) (a := 0) (b := r)
    (fun x hx => (hφ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hφ x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
  have hlin : ∀ x ∈ Set.Icc 0 r, g' x = g' 0 + x := fun x hx => by
    have := hc1 x hx
    simp only [sub_zero] at this
    linarith
  have hψ : ∀ x ∈ Set.Icc 0 r,
      HasDerivAt (fun s => g s - g' 0 * s - s * s / 2) 0 x := fun x hx => by
    have h := ((hg x hx).sub ((hasDerivAt_id x).const_mul (g' 0))).sub
      (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)
    exact h.congr_deriv (by rw [hlin x hx]; simp only [id]; ring)
  have hc2 := constant_of_has_deriv_right_zero
    (f := fun s => g s - g' 0 * s - s * s / 2) (a := 0) (b := r)
    (fun x hx => (hψ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hψ x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
  have := hc2 r ⟨hr, le_rfl⟩
  linear_combination this

/-- **Lower bound along a geodesic.** Under the hypotheses of `geodesic_quadratic`,
`g r ≥ g 0 - |g'(0)| r + r²/2`; this is `b(x) ≥ b(p) - |∇b(p)| r + r²/2` along a minimizing
segment of length `r` (using `|g'(0)| ≤ |∇b(p)|`, not proved here). -/
theorem geodesic_lower_bound (g g' : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ s ∈ Set.Icc 0 r, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Icc 0 r, HasDerivAt g' 1 s) :
    g 0 - |g' 0| * r + r ^ 2 / 2 ≤ g r := by
  have h2 : -(|g' 0| * r) ≤ g' 0 * r := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le _) hr
  rw [geodesic_quadratic g g' r hr hg hg']
  linarith

/-- **From a critical point.** Under the hypotheses of `geodesic_quadratic`, if moreover
`g'(0) = 0` (the geodesic starts at the minimum point `o` of `b`), then `g r = g 0 + r²/2`,
i.e. `b(γ(r)) = b(o) + r²/2`. -/
theorem geodesic_from_critical (g g' : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hg : ∀ s ∈ Set.Icc 0 r, HasDerivAt g (g' s) s)
    (hg' : ∀ s ∈ Set.Icc 0 r, HasDerivAt g' 1 s) (h0 : g' 0 = 0) :
    g r = g 0 + r ^ 2 / 2 := by
  rw [geodesic_quadratic g g' r hr hg hg', h0]
  ring

/-- First derivative of `r²/2`: if `r` has derivative `r'(s)` at `s`, then `r²/2` has
derivative `r r'` at `s`. -/
theorem hasDerivAt_half_sq (r r' : ℝ → ℝ) (s : ℝ) (hr : HasDerivAt r (r' s) s) :
    HasDerivAt (fun s => r s ^ 2 / 2) (r s * r' s) s := by
  have e : (fun s => r s ^ 2 / 2) = fun s => r s * r s / 2 := by
    funext y
    ring
  rw [e]
  exact ((hr.mul hr).div_const 2).congr_deriv (by ring)

/-- Second derivative of `r²/2`: if `r` has derivative `r'(s)` and `r'` has derivative `r''`
at `s`, then `r r'` has derivative `r'(s)² + r(s) r''` at `s`. This is the one-variable form
of `∇²(r²/2) = dr ⊗ dr + r ∇²r`. -/
theorem hasDerivAt_mul_deriv (r r' : ℝ → ℝ) (r'' s : ℝ) (hr : HasDerivAt r (r' s) s)
    (hr' : HasDerivAt r' r'' s) :
    HasDerivAt (fun s => r s * r' s) (r' s ^ 2 + r s * r'') s := by
  exact (hr.mul hr').congr_deriv (by ring)

/-- **`dr ⊗ dr + r ∇²r = g`, in one variable.** If `r` has derivative `r'` at `s`, `r'` has
derivative `r''` at `s`, and the second derivative of `r²/2` (the derivative of `r r'`) at `s`
is `1`, then `r'(s)² + r(s) r'' = 1`. -/
theorem dist_hessian_identity (r r' : ℝ → ℝ) (r'' s : ℝ) (hr : HasDerivAt r (r' s) s)
    (hr' : HasDerivAt r' r'' s) (h1 : HasDerivAt (fun s => r s * r' s) 1 s) :
    r' s ^ 2 + r s * r'' = 1 := by
  exact (hasDerivAt_mul_deriv r r' r'' s hr hr').unique h1

/-! ### The center (`#center`) -/

/-- **The linear coefficient.** For a fixed vector `z ∈ ℝⁿ`, `a(t) = (2t)⁻¹ z` solves
`a' = -a/t` at every `t ≠ 0`. -/
theorem center_hasDerivAt_a (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => (2 * t)⁻¹ • z) (-(1 / t) • ((2 * t)⁻¹ • z)) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t :=
    ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (mul_one 2)
  have h := (h2.inv (mul_ne_zero two_ne_zero ht)).smul_const z
  refine h.congr_deriv ?_
  rw [smul_smul]
  congr 1
  ring

/-- **The constant coefficient.** With `a(t) = (2t)⁻¹ z`, the function
`c(t) = C - (n/2) log t - |z|²/(4t)` solves `c' = -n/(2t) + |a(t)|²` at every `t ≠ 0`. -/
theorem center_hasDerivAt_c (n : ℕ) (z : EuclideanSpace ℝ (Fin n)) (C t : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => C - (n : ℝ) / 2 * Real.log t - ‖z‖ ^ 2 / (4 * t))
      (-(n : ℝ) / (2 * t) + ‖(2 * t)⁻¹ • z‖ ^ 2) t := by
  have h4 : HasDerivAt (fun t : ℝ => 4 * t) 4 t :=
    ((hasDerivAt_id t).const_mul (4 : ℝ)).congr_deriv (mul_one 4)
  have h := ((hasDerivAt_const t C).sub ((Real.hasDerivAt_log ht).const_mul ((n : ℝ) / 2))).sub
    ((hasDerivAt_const t (‖z‖ ^ 2)).fun_div h4 (mul_ne_zero four_ne_zero ht))
  refine h.congr_deriv ?_
  rw [norm_smul, Real.norm_eq_abs, mul_pow |(2 * t)⁻¹|, sq_abs]
  ring

/-- **Completing the square.** For all `x`,
`-|x|²/(4t) + ⟨a(t), x⟩ + c(t) = -|x - z|²/(4t) + C - (n/2) log t`, with `a(t) = (2t)⁻¹ z` and
`c(t) = C - (n/2) log t - |z|²/(4t)`. This is algebra and holds for every real `t`. The
heat-kernel interpretation is for `t > 0`; at `t = 0` both sides reduce to `C` under Lean's
conventions `0⁻¹ = 0` and `Real.log 0 = 0`. -/
theorem center_complete_square (n : ℕ) (z x : EuclideanSpace ℝ (Fin n)) (C t : ℝ) :
    -‖x‖ ^ 2 / (4 * t) + inner ℝ ((2 * t)⁻¹ • z) x
        + (C - (n : ℝ) / 2 * Real.log t - ‖z‖ ^ 2 / (4 * t))
      = -‖x - z‖ ^ 2 / (4 * t) + C - (n : ℝ) / 2 * Real.log t := by
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm z x]
  ring

/-- **The Gaussian.** For `t > 0`, exponentiating `f = -|x|²/(4t) + ⟨a(t), x⟩ + c(t)` gives
`u = e^C t^{-n/2} e^{-|x - z|²/(4t)}`, a fixed multiple `e^C (4π)^{n/2}` of the Euclidean heat
kernel centered at `z` (the rewriting with `4π` is not done here). `t > 0` is used for
`t^{-n/2} = e^{-(n/2) log t}`. -/
theorem center_exp (n : ℕ) (z x : EuclideanSpace ℝ (Fin n)) (C t : ℝ) (ht : 0 < t) :
    Real.exp (-‖x‖ ^ 2 / (4 * t) + inner ℝ ((2 * t)⁻¹ • z) x
        + (C - (n : ℝ) / 2 * Real.log t - ‖z‖ ^ 2 / (4 * t)))
      = Real.exp C * t ^ (-(n : ℝ) / 2) * Real.exp (-‖x - z‖ ^ 2 / (4 * t)) := by
  rw [center_complete_square, Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-! ### The moving center (`#moving`) -/

/-- **Time derivative with a moving center.** Let `u(x,t) = B(t) exp(-|x - p(t)|²/(4t))` with
`B` differentiable at `t` with derivative `B'`, `p` differentiable at `t` with velocity `p'`,
`t ≠ 0` and `B(t) ≠ 0`. Then `∂u/∂t = u (B'/B + |x - p|²/(4t²) + ⟨x - p, p'⟩/(2t))`.
`B(t) ≠ 0` is used to write `B'` as `(B'/B) B`; `t ≠ 0` to differentiate `1/(4t)`. -/
theorem moving_hasDerivAt_time {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : ℝ → ℝ) (p : ℝ → E) (B' : ℝ) (p' x : E) (t : ℝ) (ht : t ≠ 0) (hB : B t ≠ 0)
    (hBd : HasDerivAt B B' t) (hpd : HasDerivAt p p' t) :
    HasDerivAt (fun t => B t * Real.exp (-‖x - p t‖ ^ 2 / (4 * t)))
      (B t * Real.exp (-‖x - p t‖ ^ 2 / (4 * t))
        * (B' / B t + ‖x - p t‖ ^ 2 / (4 * t ^ 2) + inner ℝ (x - p t) p' / (2 * t))) t := by
  have h4 : HasDerivAt (fun t : ℝ => 4 * t) 4 t :=
    ((hasDerivAt_id t).const_mul (4 : ℝ)).congr_deriv (mul_one 4)
  have hq := (((hasDerivAt_const t x).sub hpd).norm_sq.neg).fun_div h4
    (mul_ne_zero four_ne_zero ht)
  have h := hBd.mul hq.exp
  refine h.congr_deriv ?_
  simp only [zero_sub, inner_neg_right, Pi.neg_apply, Pi.sub_apply]
  field_simp
  ring

/-- One-variable helper: for `q(s) = -(A + 2sa + s²)/(4t)`, the second derivative at `0` of
`s ↦ b e^{q(s)}` is `b e^{-A/(4t)} (a²/(4t²) - 1/(2t))`. -/
private theorem iteratedDeriv_two_gauss (b A a t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => b * Real.exp (-(A + 2 * s * a + s ^ 2) / (4 * t))) 0
      = b * Real.exp (-A / (4 * t)) * (a ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
  have e : (fun s : ℝ => b * Real.exp (-(A + 2 * s * a + s ^ 2) / (4 * t)))
      = fun s => b * Real.exp (-(A + 2 * s * a + s * s) / (4 * t)) := by
    funext s
    rw [sq]
  have hq : ∀ s : ℝ, HasDerivAt (fun s : ℝ => -(A + 2 * s * a + s * s) / (4 * t))
      (-(2 * a + 2 * s) / (4 * t)) s := fun s =>
    (((((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const a).const_add A).add
      ((hasDerivAt_id s).mul (hasDerivAt_id s))).neg.div_const (4 * t) |>.congr_deriv
      (by simp only [id]; ring)
  have hq' : HasDerivAt (fun s : ℝ => -(2 * a + 2 * s) / (4 * t)) (-2 / (4 * t)) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).const_add (2 * a)).neg.div_const
      (4 * t)).congr_deriv (by ring)
  have hd : deriv (fun s : ℝ => b * Real.exp (-(A + 2 * s * a + s * s) / (4 * t)))
      = fun s => b * (Real.exp (-(A + 2 * s * a + s * s) / (4 * t)) * (-(2 * a + 2 * s) / (4 * t)))
      := funext fun s => ((hq s).exp.const_mul b).deriv
  have h2 : HasDerivAt (fun s : ℝ =>
      b * (Real.exp (-(A + 2 * s * a + s * s) / (4 * t)) * (-(2 * a + 2 * s) / (4 * t)))) _ 0 :=
    ((hq 0).exp.mul hq').const_mul b
  rw [e, iteratedDeriv_succ, iteratedDeriv_one, hd, h2.deriv]
  have h0 : -(A + 2 * 0 * a + 0 * 0) / (4 * t) = -A / (4 * t) := by ring
  rw [h0]
  ring

/-- **Laplacian of a Gaussian.** At a fixed time `t`, with `b = B(t)` and center `P = p(t)` in
`ℝⁿ`, the Euclidean Laplacian of `x ↦ b exp(-|x - P|²/(4t))`, written as the sum over the
coordinate directions `eᵢ` of the second derivative at `s = 0` of
`s ↦ b exp(-|x + s eᵢ - P|²/(4t))`, equals `u (-n/(2t) + |x - P|²/(4t²))`. No hypothesis on
`t` is needed. The heat-kernel interpretation is for `t > 0`; at `t = 0` Lean's convention
`0⁻¹ = 0` makes the function the constant `b`, and both sides are `0`. -/
theorem moving_laplacian (n : ℕ) (b : ℝ) (P x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (∑ i, iteratedDeriv 2
        (fun s : ℝ => b * Real.exp (-‖x + s • EuclideanSpace.single i (1 : ℝ) - P‖ ^ 2 / (4 * t)))
        0)
      = b * Real.exp (-‖x - P‖ ^ 2 / (4 * t))
        * (-(n : ℝ) / (2 * t) + ‖x - P‖ ^ 2 / (4 * t ^ 2)) := by
  have hnorm : ∀ (i : Fin n) (s : ℝ), ‖x + s • EuclideanSpace.single i (1 : ℝ) - P‖ ^ 2
      = ‖x - P‖ ^ 2 + 2 * s * (x - P) i + s ^ 2 := by
    intro i s
    have e : x + s • EuclideanSpace.single i (1 : ℝ) - P
        = (x - P) + s • EuclideanSpace.single i (1 : ℝ) := by abel
    rw [e, norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp [norm_smul]
    ring
  have h1 : ∀ i : Fin n, iteratedDeriv 2
      (fun s : ℝ => b * Real.exp (-‖x + s • EuclideanSpace.single i (1 : ℝ) - P‖ ^ 2 / (4 * t)))
      0 = b * Real.exp (-‖x - P‖ ^ 2 / (4 * t)) * ((x - P) i ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) := by
    intro i
    have hf : (fun s : ℝ =>
        b * Real.exp (-‖x + s • EuclideanSpace.single i (1 : ℝ) - P‖ ^ 2 / (4 * t)))
        = fun s => b * Real.exp (-(‖x - P‖ ^ 2 + 2 * s * (x - P) i + s ^ 2) / (4 * t)) := by
      funext s
      rw [hnorm i s]
    rw [hf, iteratedDeriv_two_gauss]
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Comparing the two sides.** If, at time `t ≠ 0`,
`B'/B + |x - P|²/(4t²) + ⟨x - P, p'⟩/(2t) = -n/(2t) + |x - P|²/(4t²)` for every `x`, then
`p' = 0` (take `x = P + p'`) and `B'/B = -n/(2t)` (take `x = P`). -/
theorem moving_center_compare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (t B B' : ℝ) (P p' : E) (ht : t ≠ 0)
    (h : ∀ x : E, B' / B + ‖x - P‖ ^ 2 / (4 * t ^ 2) + inner ℝ (x - P) p' / (2 * t)
      = -(n : ℝ) / (2 * t) + ‖x - P‖ ^ 2 / (4 * t ^ 2)) :
    p' = 0 ∧ B' / B = -(n : ℝ) / (2 * t) := by
  have h0 := h P
  rw [sub_self, inner_zero_left] at h0
  have hB : B' / B = -(n : ℝ) / (2 * t) := by linear_combination h0
  refine ⟨?_, hB⟩
  have h1 := h (P + p')
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
  have h2 : ‖p'‖ ^ 2 / (2 * t) = 0 := by linear_combination h1 - hB
  have h3 : ‖p'‖ ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp h2 with h | h
    · exact h
    · exact absurd h (mul_ne_zero two_ne_zero ht)
  simpa using h3

/-- **The heat equation rules out a moving center.** Let `u(x,t) = B(t) exp(-|x-p(t)|²/(4t))`
on `ℝⁿ` with `t ≠ 0`, `B(t) ≠ 0`, `B` differentiable at `t` with derivative `B'` and `p`
differentiable at `t` with velocity `p'`. If at time `t` the time derivative of `u` equals its
Euclidean Laplacian (sum of second derivatives along the coordinate lines) at every `x`, then
`p'(t) = 0` and `B'/B = -n/(2t)`. Uses `moving_hasDerivAt_time`, `moving_laplacian`,
uniqueness of derivatives, `u ≠ 0`, and `moving_center_compare`. The conclusion concerns this
one time: `p(s) = (s - 1)² w`, `w ≠ 0`, `B(s) = exp(-n(s - 1)/2)` satisfy the hypothesis at
`t = 1` but `p(2) ≠ p(1)`. Applied at every time of an interval, it gives `p' = 0` throughout,
hence a fixed center. -/
theorem heat_rules_out_moving_center (n : ℕ) (B : ℝ → ℝ) (p : ℝ → EuclideanSpace ℝ (Fin n))
    (B' : ℝ) (p' : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : t ≠ 0) (hB : B t ≠ 0)
    (hBd : HasDerivAt B B' t) (hpd : HasDerivAt p p' t)
    (heat : ∀ x : EuclideanSpace ℝ (Fin n),
      HasDerivAt (fun t => B t * Real.exp (-‖x - p t‖ ^ 2 / (4 * t)))
        (∑ i, iteratedDeriv 2 (fun s : ℝ =>
          B t * Real.exp (-‖x + s • EuclideanSpace.single i (1 : ℝ) - p t‖ ^ 2 / (4 * t))) 0)
        t) :
    p' = 0 ∧ B' / B t = -(n : ℝ) / (2 * t) := by
  refine moving_center_compare n t (B t) B' (p t) p' ht (fun x => ?_)
  have hu := (moving_hasDerivAt_time B p B' p' x t ht hB hBd hpd).unique (heat x)
  rw [moving_laplacian n (B t) (p t) x t] at hu
  exact mul_left_cancel₀ (mul_ne_zero hB (Real.exp_pos _).ne') hu

end RicciFlow.Analysis.LiYauEqualityGaussian
