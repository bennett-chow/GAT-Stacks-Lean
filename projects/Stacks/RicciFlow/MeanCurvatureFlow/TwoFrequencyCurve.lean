/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Topology.Order.IntermediateValue

/-! # A two-frequency curve shortening flow in `ℝ⁴`

Source: Differential Geometry Stacks Project, mean curvature flow, heat balls,
`/threetheorems/mean-curvature-flow/heat-balls/frequencies.html` (`#powers`, `#check`,
`#length`, `#compare-times`).

For real amplitudes `a, b` consider the closed curve in `ℝ⁴`
`X(θ) = (a cos θ, a sin θ, b cos 2θ, b sin 2θ)`, `θ ∈ [0, 2π]`.
Its velocity `X′` has constant squared length `Q = a² + 4b²`, and its acceleration
`X″ = -(a cos θ, a sin θ, 4b cos 2θ, 4b sin 2θ)` is orthogonal to `X′`. When `Q ≠ 0`
the arclength is `s = √Q θ`, so the curvature vector `d²X/ds²` equals `Q⁻¹ X″`.

**Flow.** Curve shortening flow `∂ₜX = d²X/ds²` keeps this shape class exactly when
`a′ = -a/Q` and `b′ = -4b/Q`. The factor `4 = k²` for the frequency `k = 2` is the
point: the choice `a = r`, `b = r⁴` is consistent, since `(r⁴)′ = 4r³r′ = -4r⁴/Q` when
`r′ = -r/Q`, with `Q = r² + 4r⁸`. The curve-shortening interpretation needs `Q > 0`
(an immersed curve); the algebraic derivative identity also holds at `Q = 0`, where Lean's
`x / 0 = 0` makes both sides vanish, but there it has no geometric meaning.

**Clock.** Along that solution `(r² + r⁸)′ = (2r + 8r⁷) r′ = -2`, so with `r(0) = 1`
one gets `r² + r⁸ = 2(1 - t)`. For each `t < 1` this equation has exactly one positive
root.

**Lifetime and shape.** `‖X‖² = a² + b²`, so on `[0, T)` every point of the curve lies on
the sphere of squared radius `r² + r⁸ = 2(1 - t)` about the origin: this is `R² - 2mt` with
`R² = 2` and `m = 1`, equality in the distance estimate. The hypotheses hold equally on a
shortened interval, so they give `T ≤ 1` but not `T = 1`. The remaining argument for
attainment of the lifetime bound `R²/(2m) = 1` is not formalized here: for `r > 0`,
`F(r) = r² + r⁸` has `F′(r) = 2Q/r > 0`, so the inverse function theorem gives a smooth
positive root of `F(r) = 2(1 - t)` for every `t < 1`, with `r′ = -2/F′(r) = -r/Q`; as
`t ↑ 1`, `r² ≤ 2(1 - t)` forces both circles to collapse. Pointwise existence and uniqueness
of the root (`existsUnique_clock_radius`) do not by themselves give differentiability.
The curve still changes shape: the length divided by `2π` times the radius is
`√((1 + 4r⁶)/(1 + r⁶))`, strictly increasing in `r > 0`, with value `√(5/2)` at the
start `r = 1`.

The existence of the clock function `r` itself (an ODE solution) is not constructed
here; the clock statements take it as a hypothesis.
-/

namespace RicciFlow.MeanCurvatureFlow.TwoFrequencyCurve

/-- The two-frequency curve `X(θ) = (a cos θ, a sin θ, b cos 2θ, b sin 2θ)` in `ℝ⁴`:
a circle of radius `|a|` in the first coordinate plane, traversed once, together with
a circle of radius `|b|` in the second plane, traversed twice. -/
noncomputable def curve (a b θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[a * Real.cos θ, a * Real.sin θ, b * Real.cos (2 * θ), b * Real.sin (2 * θ)]

/-- The velocity `∂_θ X = (-a sin θ, a cos θ, -2b sin 2θ, 2b cos 2θ)` of `curve a b`
(see `hasDerivAt_curve`). -/
noncomputable def velocity (a b θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-(a * Real.sin θ), a * Real.cos θ, -(2 * b * Real.sin (2 * θ)), 2 * b * Real.cos (2 * θ)]

/-- The acceleration `∂²_θ X = -(a cos θ, a sin θ, 4b cos 2θ, 4b sin 2θ)` of `curve a b`
(see `hasDerivAt_velocity`). The second frequency is multiplied by `2² = 4`. -/
noncomputable def acceleration (a b θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  -!₂[a * Real.cos θ, a * Real.sin θ, 4 * b * Real.cos (2 * θ), 4 * b * Real.sin (2 * θ)]

/-- The squared speed `Q = a² + 4b² = ‖∂_θ X‖²` of `curve a b` (see `norm_velocity_sq`).
It is nonnegative, and zero only when `a = b = 0`. -/
def speedSq (a b : ℝ) : ℝ := a ^ 2 + 4 * b ^ 2

/-- The curvature vector `Q⁻¹ ∂²_θ X` of `curve a b`. For `Q ≠ 0` it is the second
derivative of the unit-speed reparametrization `σ ↦ X(σ/√Q)` (see
`arclength_curvatureVector`); it is the velocity of curve shortening flow. -/
noncomputable def curvatureVector (a b θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (speedSq a b)⁻¹ • acceleration a b θ

/-- The normalized length along the clock solution `a = r`, `b = r⁴`: the length
`2π√Q` of the curve divided by `2π` times the radius `√(r² + r⁸) = ‖X‖` of the sphere
that contains it. A self-similar shrinking curve would keep this ratio constant. -/
noncomputable def lengthRatio (r : ℝ) : ℝ :=
  Real.sqrt (speedSq r (r ^ 4)) / Real.sqrt (r ^ 2 + r ^ 8)

/-- Componentwise differentiation of a curve in `EuclideanSpace ℝ (Fin 4)`. -/
theorem hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ x : ℝ}
    (h₀ : HasDerivAt f₀ d₀ x) (h₁ : HasDerivAt f₁ d₁ x) (h₂ : HasDerivAt f₂ d₂ x)
    (h₃ : HasDerivAt f₃ d₃ x) :
    HasDerivAt (fun y => !₂[f₀ y, f₁ y, f₂ y, f₃ y]) !₂[d₀, d₁, d₂, d₃] x := by
  have h : HasDerivAt (fun y => ![f₀ y, f₁ y, f₂ y, f₃ y]) ![d₀, d₁, d₂, d₃] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt x h

/-- The squared Euclidean norm of `(x, y, z, w)` is `x² + y² + z² + w²`. -/
theorem norm_sq_vec4 (x y z w : ℝ) :
    ‖(!₂[x, y, z, w] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The Euclidean inner product of two vectors of `ℝ⁴` written in coordinates. -/
theorem inner_vec4 (x y z w x' y' z' w' : ℝ) :
    inner ℝ (!₂[x, y, z, w] : EuclideanSpace ℝ (Fin 4)) !₂[x', y', z', w'] =
      x * x' + y * y' + z * z' + w * w' := by
  simp [PiLp.inner_apply, Fin.sum_univ_four]
  ring

/-- Equal coordinates give equal vectors of `ℝ⁴`. -/
theorem vec4_congr {x y z w x' y' z' w' : ℝ} (hx : x = x') (hy : y = y') (hz : z = z')
    (hw : w = w') :
    (!₂[x, y, z, w] : EuclideanSpace ℝ (Fin 4)) = !₂[x', y', z', w'] := by
  subst hx hy hz hw
  rfl

/-- A scalar multiple of a negated vector of `ℝ⁴`, in coordinates. -/
theorem smul_neg_vec4 (c x y z w : ℝ) :
    c • -(!₂[x, y, z, w] : EuclideanSpace ℝ (Fin 4)) =
      !₂[-(c * x), -(c * y), -(c * z), -(c * w)] := by
  ext i
  fin_cases i <;> simp

/-- **Velocity.** `∂_θ X(θ) = (-a sin θ, a cos θ, -2b sin 2θ, 2b cos 2θ)`, for all real
`a, b, θ`. The factor `2` in the last two entries is the chain rule for `2θ`. -/
theorem hasDerivAt_curve (a b θ : ℝ) :
    HasDerivAt (fun φ => curve a b φ) (velocity a b θ) θ := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  exact hasDerivAt_vec4 (((Real.hasDerivAt_cos θ).const_mul a).congr_deriv (by ring))
    ((Real.hasDerivAt_sin θ).const_mul a)
    ((h2.cos.const_mul b).congr_deriv (by ring)) ((h2.sin.const_mul b).congr_deriv (by ring))

/-- **Constant speed.** `‖∂_θ X‖² = a² sin²θ + a² cos²θ + 4b² sin²2θ + 4b² cos²2θ
= a² + 4b² = Q`, independently of `θ`. -/
theorem norm_velocity_sq (a b θ : ℝ) : ‖velocity a b θ‖ ^ 2 = speedSq a b := by
  rw [velocity, norm_sq_vec4, speedSq]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ +
    4 * b ^ 2 * Real.sin_sq_add_cos_sq (2 * θ)

/-- **Acceleration.** `∂²_θ X(θ) = -(a cos θ, a sin θ, 4b cos 2θ, 4b sin 2θ)`: each
frequency `k` contributes `-k²` times its own circle, here `k = 1` and `k = 2`. -/
theorem hasDerivAt_velocity (a b θ : ℝ) :
    HasDerivAt (fun φ => velocity a b φ) (acceleration a b θ) θ := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hacc : acceleration a b θ = !₂[-(a * Real.cos θ), -(a * Real.sin θ),
      -(4 * b * Real.cos (2 * θ)), -(4 * b * Real.sin (2 * θ))] := by
    rw [acceleration, ← one_smul ℝ (-_), smul_neg_vec4]
    simp only [one_mul]
  rw [hacc]
  exact hasDerivAt_vec4 ((Real.hasDerivAt_sin θ).const_mul a).neg
    (((Real.hasDerivAt_cos θ).const_mul a).congr_deriv (by ring))
    ((h2.sin.const_mul (2 * b)).neg.congr_deriv (by ring))
    ((h2.cos.const_mul (2 * b)).congr_deriv (by ring))

/-- **Orthogonality.** `⟪∂_θ X, ∂²_θ X⟫ = 0`: the acceleration of a constant-speed curve is
normal to it, so `Q⁻¹ ∂²_θ X` is a normal (curvature) vector. -/
theorem inner_velocity_acceleration (a b θ : ℝ) :
    inner ℝ (velocity a b θ) (acceleration a b θ) = 0 := by
  rw [velocity, acceleration, inner_neg_right, inner_vec4]
  ring

/-- **Curvature vector.** If `Q = a² + 4b² ≠ 0`, the reparametrization
`σ ↦ X(σ/√Q)` has unit speed, velocity `(√Q)⁻¹ ∂_θ X(σ/√Q)`, and second derivative
`curvatureVector a b (σ/√Q) = Q⁻¹ ∂²_θ X(σ/√Q)`. The hypothesis `Q ≠ 0` is used to get
`√Q > 0`, which gives unit speed and `(√Q)⁻¹ (√Q)⁻¹ = Q⁻¹`. -/
theorem arclength_curvatureVector {a b : ℝ} (hQ : speedSq a b ≠ 0) (σ : ℝ) :
    ‖(Real.sqrt (speedSq a b))⁻¹ • velocity a b (σ / Real.sqrt (speedSq a b))‖ = 1 ∧
    HasDerivAt (fun τ => curve a b (τ / Real.sqrt (speedSq a b)))
      ((Real.sqrt (speedSq a b))⁻¹ • velocity a b (σ / Real.sqrt (speedSq a b))) σ ∧
    HasDerivAt (fun τ => (Real.sqrt (speedSq a b))⁻¹ • velocity a b (τ / Real.sqrt (speedSq a b)))
      (curvatureVector a b (σ / Real.sqrt (speedSq a b))) σ := by
  have hnn : 0 ≤ speedSq a b := by unfold speedSq; positivity
  have hc : 0 < Real.sqrt (speedSq a b) := Real.sqrt_pos.2 (lt_of_le_of_ne hnn (Ne.symm hQ))
  have hh : HasDerivAt (fun τ : ℝ => τ / Real.sqrt (speedSq a b))
      (Real.sqrt (speedSq a b))⁻¹ σ := by
    simpa using (hasDerivAt_id σ).div_const (Real.sqrt (speedSq a b))
  refine ⟨?_, ?_, ?_⟩
  · have hv : ‖velocity a b (σ / Real.sqrt (speedSq a b))‖ = Real.sqrt (speedSq a b) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_velocity_sq]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, hv, inv_mul_cancel₀ hc.ne']
  · exact (hasDerivAt_curve a b _).scomp σ hh
  · refine (((hasDerivAt_velocity a b _).scomp σ hh).const_smul
      (Real.sqrt (speedSq a b))⁻¹).congr_deriv ?_
    rw [curvatureVector, smul_smul, ← mul_inv, Real.mul_self_sqrt hnn]

/-- **The flow equation.** Let `a, b : ℝ → ℝ` satisfy, at time `t`,
`a′ = -a/Q` and `b′ = -4b/Q` with `Q = a² + 4b²`. Then for every `θ`,
`∂ₜ X(a(t), b(t), θ) = curvatureVector (a t) (b t) θ`: the curves move by curve shortening
flow. The coefficients `-1` and `-4` are `-k²` for the frequencies `k = 1, 2`. (If `Q = 0`
both sides vanish, since `x / 0 = 0` in Lean; no hypothesis on `Q` is needed.) -/
theorem hasDerivAt_curve_flow {a b : ℝ → ℝ} {t : ℝ}
    (ha : HasDerivAt a (-a t / speedSq (a t) (b t)) t)
    (hb : HasDerivAt b (-4 * b t / speedSq (a t) (b t)) t) (θ : ℝ) :
    HasDerivAt (fun s => curve (a s) (b s) θ) (curvatureVector (a t) (b t) θ) t := by
  refine (hasDerivAt_vec4 (ha.mul_const (Real.cos θ)) (ha.mul_const (Real.sin θ))
    (hb.mul_const (Real.cos (2 * θ))) (hb.mul_const (Real.sin (2 * θ)))).congr_deriv ?_
  rw [curvatureVector, acceleration, smul_neg_vec4]
  exact vec4_congr (by ring) (by ring) (by ring) (by ring)

/-- **The clock solution flows.** If `r′ = -r/Q` at time `t`, with `Q = r² + 4r⁸`, then
`a = r`, `b = r⁴` satisfy the flow equation at `t`, because
`(r⁴)′ = 4r³ r′ = -4r⁴/Q`; hence `X(r, r⁴, ·)` moves by curve shortening flow. -/
theorem hasDerivAt_clock_curve {r : ℝ → ℝ} {t : ℝ}
    (hr : HasDerivAt r (-r t / speedSq (r t) (r t ^ 4)) t) (θ : ℝ) :
    HasDerivAt (fun s => curve (r s) (r s ^ 4) θ) (curvatureVector (r t) (r t ^ 4) θ) t := by
  have hb : HasDerivAt (fun s => r s ^ 4) (-4 * r t ^ 4 / speedSq (r t) (r t ^ 4)) t := by
    refine (hr.fun_pow 4).congr_deriv ?_
    rw [show (4 - 1 : ℕ) = 3 from rfl]
    push_cast
    ring
  exact hasDerivAt_curve_flow hr hb θ

/-- **The clock.** Let `r` solve `r′ = -r/Q`, `Q = r² + 4r⁸`, on `[0, T)`, stay positive
there, and start at `r(0) = 1`. Then `r(t)² + r(t)⁸ = 2(1 - t)` on `[0, T)`.
Positivity gives `Q ≠ 0`, so `(r² + r⁸)′ = (2r + 8r⁷)(-r/Q) = -2(r² + 4r⁸)/Q = -2`;
the two sides agree at `t = 0` and have the same derivative. -/
theorem clock_sq_add_pow_eight {r : ℝ → ℝ} {T : ℝ}
    (hr : ∀ t ∈ Set.Ico 0 T, HasDerivAt r (-r t / speedSq (r t) (r t ^ 4)) t)
    (hpos : ∀ t ∈ Set.Ico 0 T, 0 < r t) (h0 : r 0 = 1) :
    ∀ t ∈ Set.Ico 0 T, r t ^ 2 + r t ^ 8 = 2 * (1 - t) := by
  have hg : ∀ x ∈ Set.Ico 0 T, HasDerivAt (fun s => r s ^ 2 + r s ^ 8) (-2) x := by
    intro x hx
    have hq : speedSq (r x) (r x ^ 4) = r x ^ 2 + 4 * r x ^ 8 := by unfold speedSq; ring
    have hQ : r x ^ 2 + 4 * r x ^ 8 ≠ 0 := by
      have h1 := pow_pos (hpos x hx) 2
      have h2 := pow_pos (hpos x hx) 8
      linarith
    refine (((hr x hx).fun_pow 2).add ((hr x hx).fun_pow 8)).congr_deriv ?_
    have hr0 : r x ≠ 0 := (hpos x hx).ne'
    rw [hq]
    field_simp
    ring
  have hlin : ∀ x : ℝ, HasDerivAt (fun s : ℝ => 2 * (1 - s)) (-2) x := fun x =>
    (((hasDerivAt_id x).const_sub 1).const_mul 2).congr_deriv (by ring)
  intro t ht
  have key := eq_of_has_deriv_right_eq (a := 0) (b := t) (f := fun s => r s ^ 2 + r s ^ 8)
    (g := fun s : ℝ => 2 * (1 - s)) (f' := fun _ => -2)
    (fun x hx => (hg x ⟨hx.1, hx.2.trans ht.2⟩).hasDerivWithinAt)
    (fun x _ => (hlin x).hasDerivWithinAt)
    (fun x hx => (hg x ⟨hx.1, hx.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt)
    (fun x _ => (hlin x).continuousAt.continuousWithinAt)
    (by simp only [h0]; norm_num)
  exact key t ⟨ht.1, le_rfl⟩

/-- **The clock radius exists.** For each `t < 1` there is exactly one `ρ > 0` with
`ρ² + ρ⁸ = 2(1 - t)`. Existence: the intermediate value theorem on `[0, 2(1 - t) + 1]`;
uniqueness: `ρ ↦ ρ² + ρ⁸` is strictly increasing on `ρ > 0`. The hypothesis `t < 1`
makes the right side positive. -/
theorem existsUnique_clock_radius {t : ℝ} (ht : t < 1) :
    ∃! ρ : ℝ, 0 < ρ ∧ ρ ^ 2 + ρ ^ 8 = 2 * (1 - t) := by
  set c := 2 * (1 - t) with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hcont : ContinuousOn (fun ρ : ℝ => ρ ^ 2 + ρ ^ 8) (Set.Icc 0 (c + 1)) :=
    (by fun_prop : Continuous fun ρ : ℝ => ρ ^ 2 + ρ ^ 8).continuousOn
  have hmem : c ∈ Set.Icc ((fun ρ : ℝ => ρ ^ 2 + ρ ^ 8) 0)
      ((fun ρ : ℝ => ρ ^ 2 + ρ ^ 8) (c + 1)) := by
    refine ⟨by norm_num; exact hc.le, ?_⟩
    have h1 : c ≤ (c + 1) ^ 2 := by nlinarith
    have h2 : 0 ≤ (c + 1) ^ 8 := by positivity
    change c ≤ (c + 1) ^ 2 + (c + 1) ^ 8
    linarith
  obtain ⟨ρ, ⟨hρ0, -⟩, hρ⟩ := intermediate_value_Icc (by linarith) hcont hmem
  have hρ' : ρ ^ 2 + ρ ^ 8 = c := hρ
  have hpos : 0 < ρ := by
    rcases hρ0.lt_or_eq with h | h
    · exact h
    · subst h
      norm_num at hρ'
      linarith
  refine ⟨ρ, ⟨hpos, hρ'⟩, fun y hy => ?_⟩
  rcases lt_trichotomy y ρ with h | h | h
  · have h1 := pow_lt_pow_left₀ h hy.1.le (two_ne_zero)
    have h2 := pow_lt_pow_left₀ h hy.1.le (by norm_num : (8 : ℕ) ≠ 0)
    linarith [hy.2]
  · exact h
  · have h1 := pow_lt_pow_left₀ h hpos.le (two_ne_zero)
    have h2 := pow_lt_pow_left₀ h hpos.le (by norm_num : (8 : ℕ) ≠ 0)
    linarith [hy.2]

/-- **Distance from the origin.** `‖X(a, b, θ)‖² = a² + b²` for every `θ`: the curve lies
on the round sphere of radius `√(a² + b²)` about the origin. -/
theorem norm_curve_sq (a b θ : ℝ) : ‖curve a b θ‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [curve, norm_sq_vec4]
  linear_combination a ^ 2 * Real.sin_sq_add_cos_sq θ + b ^ 2 * Real.sin_sq_add_cos_sq (2 * θ)

/-- **Equality in the distance estimate.** Under the hypotheses of `clock_sq_add_pow_eight`,
every point of the evolving curve satisfies `‖X(r(t), r(t)⁴, θ)‖² = 2(1 - t)` on `[0, T)`.
This is `R² - 2mt` with `R² = 2` and `m = 1`. It forces `T ≤ 1`; that the solution lives
until `T = 1`, so that the lifetime bound `R²/(2m) = 1` is attained, needs the
inverse-function argument in the module docstring and is not proved here. -/
theorem norm_clock_curve_sq {r : ℝ → ℝ} {T : ℝ}
    (hr : ∀ t ∈ Set.Ico 0 T, HasDerivAt r (-r t / speedSq (r t) (r t ^ 4)) t)
    (hpos : ∀ t ∈ Set.Ico 0 T, 0 < r t) (h0 : r 0 = 1) :
    ∀ t ∈ Set.Ico 0 T, ∀ θ : ℝ, ‖curve (r t) (r t ^ 4) θ‖ ^ 2 = 2 * (1 - t) := by
  intro t ht θ
  rw [norm_curve_sq]
  linear_combination clock_sq_add_pow_eight hr hpos h0 t ht

/-- The normalized length in closed form: for `r ≠ 0`,
`√(r² + 4r⁸)/√(r² + r⁸) = √((1 + 4r⁶)/(1 + r⁶))` (divide by `r² > 0`). -/
theorem lengthRatio_eq {r : ℝ} (hr : r ≠ 0) :
    lengthRatio r = Real.sqrt ((1 + 4 * r ^ 6) / (1 + r ^ 6)) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have h6 : 0 ≤ r ^ 6 := by positivity
  have hden : r ^ 2 + r ^ 8 ≠ 0 := by
    have : r ^ 8 = r ^ 2 * r ^ 6 := by ring
    nlinarith
  have hden' : 1 + r ^ 6 ≠ 0 := by linarith
  rw [lengthRatio, speedSq, ← Real.sqrt_div' _ (by positivity)]
  congr 1
  rw [div_eq_div_iff hden hden']
  ring

/-- **The shape changes.** The normalized length `√((1 + 4r⁶)/(1 + r⁶)) = √(4 - 3/(1 + r⁶))`
is strictly increasing in `r > 0`; so it strictly decreases in time as `r` decreases, and
the curve is not a shrinking copy of itself. -/
theorem lengthRatio_strictMonoOn : StrictMonoOn lengthRatio (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : (0 : ℝ) < x := hx
  have hy' : (0 : ℝ) < y := hy
  rw [lengthRatio_eq hx'.ne', lengthRatio_eq hy'.ne']
  have hx6 : 0 < x ^ 6 := pow_pos hx' 6
  have hy6 : 0 < y ^ 6 := pow_pos hy' 6
  have h6 : x ^ 6 < y ^ 6 := pow_lt_pow_left₀ hxy hx'.le (by norm_num)
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- At the start `r = 1` the normalized length is `√(5/2) ≈ 1.581`. -/
theorem lengthRatio_one : lengthRatio 1 = Real.sqrt (5 / 2) := by
  rw [lengthRatio_eq one_ne_zero]
  norm_num

end RicciFlow.MeanCurvatureFlow.TwoFrequencyCurve
