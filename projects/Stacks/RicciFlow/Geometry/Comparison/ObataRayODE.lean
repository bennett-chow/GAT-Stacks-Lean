/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-! # One-variable steps in Obata's rigidity theorem

Source: Geometric Analysis, *Obata's rigidity theorem*
(`geometric-analysis/harmonic-functions/obata.html`, sections `#proof`, `#rays`, `#radial`,
`#separation`, `#poles`, `#radius-test`, `#dimension`).

Obata's theorem says that a complete connected manifold of dimension at least two carrying a
nonconstant solution of `∇²u = -k u g` (with `k > 0`) is a round sphere of radius `1/√k`. Its
proof reduces to ordinary differential equations along geodesics. This file proves those
one-variable steps, with no manifolds involved. Fix `k > 0`, put `a = √k`, and write
`C(r) = cos(a r)` (`rayCos k r`) and `S(r) = sin(a r)/a` (`raySin k r`), so `S'(0) = 1`.

* Model and uniqueness. `C' = -k S`, `S' = C`, and `v = v₀ C + v₁ S` solves `v'' = -k v`
  with `v(0) = v₀`, `v'(0) = v₁` (`model_solution`). Every solution of `u'' = -k u` on `ℝ`
  is of this form, by the energy `(w')² + k w²` of the difference (`ode_unique`).
* A positive maximum. If `v'(0) = v₁ > 0`, then at some `r ∈ (0, π/a)` we have `v'(r) = 0` and
  `v(r) = √(v₀² + v₁²/k) > 0`, and this value bounds `v` on all of `ℝ`
  (`exists_critical_max`).
* The value recovers the length walked. `C` is strictly decreasing on `[0, π/a]`, hence
  injective there, `S > 0` on `(0, π/a)`, `C(0) = 1`, `C(π/a) = -1`, `S(0) = S(π/a) = 0`.
* Separation. For a vector-valued `J` with `J' = (C/S) J` on `(0, π/a)`, the quotient `J/S`
  has derivative zero there and is constant (`inv_raySin_smul_eq`). If `J(0) = 0` and
  `J'(0) = w` then `J/S → w` as `r → 0⁺` (`tendsto_inv_raySin_smul`), so `J(r) = S(r) w`
  and `‖J(r)‖ = S(r) ‖w‖` for `0 < r < π/a` (`separation`). On the manifold `J` is a
  variation field written in a parallel frame; the parallel frame itself is not formalized
  here.
* Radius test. For `a > 0` and orthonormal `e₁, e₂`, the great circle
  `γ(t) = a (cos(t/a) e₁ + sin(t/a) e₂)` has unit speed and `γ'' = -(1/a²) γ`
  (`greatCircle_radius_test`); for a continuous linear `ℓ`, `v = ℓ ∘ γ` has `v'' = -v/a²`
  (`linear_along_greatCircle`), so the coefficient is `k = a⁻²`.
* Dimension one. `cos(a r)` has period `4π/a`, so it is defined on the circle of length `4π/a`;
  the two rays from `0` reach `π/a` and `-π/a`, which are distinct points of that circle, and
  both carry the value `-1` (`dimension_one`).

The geometric steps (geodesics, the Hessian equation, parallel transport, the polar map and
the filling of the poles) are not proved here.
-/

namespace RicciFlow.Geometry.Comparison.ObataRayODE

open Real Filter Topology Set

/-- The model value `C(r) = cos(√k r)` along a ray. With `u(p) = 1` at the pole, the solution
of `u'' = -k u`, `u(0) = 1`, `u'(0) = 0` is `C`. -/
noncomputable def rayCos (k r : ℝ) : ℝ := Real.cos (Real.sqrt k * r)

/-- The model separation `S(r) = sin(√k r)/√k`, normalized so that `S'(0) = 1` when `k > 0`.
For `k = 0` the formula gives the junk value `0`; every result below that uses `S` assumes
`k > 0`. -/
noncomputable def raySin (k r : ℝ) : ℝ := Real.sin (Real.sqrt k * r) / Real.sqrt k

/-- The great circle `γ(t) = a (cos(t/a) e₁ + sin(t/a) e₂)` of radius `a` through `a e₁`,
parametrized by arc length when `a > 0` and `e₁, e₂` are orthonormal. -/
noncomputable def greatCircle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (e₁ e₂ : F) (t : ℝ) : F :=
  a • (Real.cos (t / a) • e₁ + Real.sin (t / a) • e₂)

/-- The velocity `γ'(t) = -sin(t/a) e₁ + cos(t/a) e₂` of `greatCircle a e₁ e₂` (for `a ≠ 0`). -/
noncomputable def greatCircleVel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : ℝ) (e₁ e₂ : F) (t : ℝ) : F :=
  (-Real.sin (t / a)) • e₁ + Real.cos (t / a) • e₂

private lemma hasDerivAt_sqrt_mul (k r : ℝ) :
    HasDerivAt (fun t => Real.sqrt k * t) (Real.sqrt k) r := by
  simpa using (hasDerivAt_id' r).const_mul (Real.sqrt k)

/-- `C' = -k S`. Only `k ≥ 0` is used, so that `(√k)² = k`; at `k = 0` both sides vanish. -/
theorem hasDerivAt_rayCos {k : ℝ} (hk : 0 ≤ k) (r : ℝ) :
    HasDerivAt (rayCos k) (-k * raySin k r) r := by
  change HasDerivAt (fun t => Real.cos (Real.sqrt k * t)) (-k * raySin k r) r
  convert (hasDerivAt_sqrt_mul k r).cos using 1
  have hk2 : k = Real.sqrt k * Real.sqrt k := (Real.mul_self_sqrt hk).symm
  rcases eq_or_ne (Real.sqrt k) 0 with h0 | h0
  · simp only [raySin, h0, div_zero, mul_zero]
  · have hss : Real.sqrt k * (Real.sqrt k)⁻¹ = 1 := mul_inv_cancel₀ h0
    rw [raySin]
    linear_combination (-(Real.sin (Real.sqrt k * r) * (Real.sqrt k)⁻¹)) * hk2
      - Real.sin (Real.sqrt k * r) * Real.sqrt k * hss

/-- `S' = C`. Here `k > 0` makes `√k ≠ 0`, so the division by `√k` cancels. -/
theorem hasDerivAt_raySin {k : ℝ} (hk : 0 < k) (r : ℝ) :
    HasDerivAt (raySin k) (rayCos k r) r := by
  change HasDerivAt (fun t => Real.sin (Real.sqrt k * t) / Real.sqrt k) (rayCos k r) r
  convert ((hasDerivAt_sqrt_mul k r).sin).div_const (Real.sqrt k) using 1
  rw [rayCos, mul_div_assoc, div_self (Real.sqrt_pos.2 hk).ne', mul_one]

/-- The model solution `v = v₀ C + v₁ S` has `v(0) = v₀`, `v'(0) = v₁`,
`v' = v₁ C - k v₀ S` and `v'' = -k v`. -/
theorem model_solution {k : ℝ} (hk : 0 < k) (v₀ v₁ : ℝ) :
    v₀ * rayCos k 0 + v₁ * raySin k 0 = v₀ ∧
    v₁ * rayCos k 0 - k * v₀ * raySin k 0 = v₁ ∧
    ∀ r, HasDerivAt (fun t => v₀ * rayCos k t + v₁ * raySin k t)
        (v₁ * rayCos k r - k * v₀ * raySin k r) r ∧
      HasDerivAt (fun t => v₁ * rayCos k t - k * v₀ * raySin k t)
        (-k * (v₀ * rayCos k r + v₁ * raySin k r)) r := by
  refine ⟨by simp [rayCos, raySin], by simp [rayCos, raySin], fun r => ⟨?_, ?_⟩⟩
  · convert ((hasDerivAt_rayCos hk.le r).const_mul v₀).add
      ((hasDerivAt_raySin hk r).const_mul v₁) using 1
    ring
  · convert ((hasDerivAt_rayCos hk.le r).const_mul v₁).sub
      ((hasDerivAt_raySin hk r).const_mul (k * v₀)) using 1
    ring

/-- Energy: a solution of `w'' = -k w` (`k > 0`) with `w(0) = w'(0) = 0` vanishes, because
`E = (w')² + k w²` has `E' = 2 w'(-k w) + 2 k w w' = 0`, so `E ≡ E(0) = 0`, and `k > 0`
gives `w = 0`. -/
private lemma energy_zero {k : ℝ} (hk : 0 < k) {w w' : ℝ → ℝ}
    (hw : ∀ r, HasDerivAt w (w' r) r) (hw' : ∀ r, HasDerivAt w' (-k * w r) r)
    (h0 : w 0 = 0) (h0' : w' 0 = 0) (r : ℝ) : w r = 0 := by
  have hE : ∀ r, HasDerivAt (fun t => w' t * w' t + k * (w t * w t)) 0 r := fun r => by
    convert ((hw' r).mul (hw' r)).add (((hw r).mul (hw r)).const_mul k) using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun r => (hE r).differentiableAt)
    (fun r => (hE r).deriv) r 0
  simp only [h0, h0', mul_zero, add_zero] at hc
  have h1 : k * (w r * w r) = 0 := by
    nlinarith [mul_self_nonneg (w' r), mul_nonneg hk.le (mul_self_nonneg (w r))]
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hk.ne')

/-- Uniqueness for `u'' = -k u` with `k > 0`: a twice differentiable `u` (derivative `u'`)
equals `u(0) C + u'(0) S`. The difference with the model has zero energy (see the module
docstring). -/
theorem ode_unique {k : ℝ} (hk : 0 < k) {u u' : ℝ → ℝ}
    (hu : ∀ r, HasDerivAt u (u' r) r) (hu' : ∀ r, HasDerivAt u' (-k * u r) r) :
    u = fun r => u 0 * rayCos k r + u' 0 * raySin k r := by
  obtain ⟨m0, m0', hm⟩ := model_solution hk (u 0) (u' 0)
  have key := energy_zero hk
    (w := fun t => u t - (u 0 * rayCos k t + u' 0 * raySin k t))
    (w' := fun t => u' t - (u' 0 * rayCos k t - k * u 0 * raySin k t))
    (fun r => (hu r).sub (hm r).1)
    (fun r => by
      convert (hu' r).sub (hm r).2 using 1
      ring)
    (by simp only [m0, sub_self]) (by simp only [m0', sub_self])
  funext r
  have := key r
  linarith

/-- A positive maximum in time less than `π/√k`. For `v = v₀ C + v₁ S` with `v₁ = v'(0) > 0`,
put `A = √(v₀² + v₁²/k)`. Then `A > 0`, `v ≤ A` on `ℝ`, and some `r ∈ (0, π/√k)` has
`v'(r) = v₁ C(r) - k v₀ S(r) = 0` and `v(r) = A`. Write `v = A cos(√k r - θ)` with
`θ = arccos(v₀/A) ∈ (0, π)`; the hypothesis `v₁ > 0` gives `|v₀| < A`, so `θ < π`. -/
theorem exists_critical_max {k : ℝ} (hk : 0 < k) (v₀ : ℝ) {v₁ : ℝ} (hv₁ : 0 < v₁) :
    0 < Real.sqrt (v₀ ^ 2 + v₁ ^ 2 / k) ∧
    (∀ t, v₀ * rayCos k t + v₁ * raySin k t ≤ Real.sqrt (v₀ ^ 2 + v₁ ^ 2 / k)) ∧
    ∃ r ∈ Ioo 0 (π / Real.sqrt k), v₁ * rayCos k r - k * v₀ * raySin k r = 0 ∧
      v₀ * rayCos k r + v₁ * raySin k r = Real.sqrt (v₀ ^ 2 + v₁ ^ 2 / k) := by
  have hpos : 0 < v₀ ^ 2 + v₁ ^ 2 / k := by
    have := div_pos (pow_pos hv₁ 2) hk
    nlinarith [sq_nonneg v₀]
  obtain ⟨A, hA⟩ : ∃ A, A = Real.sqrt (v₀ ^ 2 + v₁ ^ 2 / k) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt k := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hk
  have hks : k = s ^ 2 := by rw [hs, Real.sq_sqrt hk.le]
  have hApos : 0 < A := hA ▸ Real.sqrt_pos.2 hpos
  have hA2 : A ^ 2 = v₀ ^ 2 + v₁ ^ 2 / s ^ 2 := by rw [hA, Real.sq_sqrt hpos.le, hks]
  have hss : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
  have hAA : A * A⁻¹ = 1 := mul_inv_cancel₀ hApos.ne'
  rw [← hA]
  simp only [rayCos, raySin, ← hs]
  rw [hks]
  refine ⟨hApos, fun t => ?_, ?_⟩
  · have hcs := Real.sin_sq_add_cos_sq (s * t)
    have e : (v₀ * Real.cos (s * t) + v₁ / s * Real.sin (s * t)) ^ 2
        + (v₀ * Real.sin (s * t) - v₁ / s * Real.cos (s * t)) ^ 2
        = (v₀ ^ 2 + (v₁ / s) ^ 2) * (Real.sin (s * t) ^ 2 + Real.cos (s * t) ^ 2) := by ring
    rw [hcs, mul_one, div_pow] at e
    have key : (v₀ * Real.cos (s * t) + v₁ / s * Real.sin (s * t)) ^ 2 ≤ A ^ 2 := by
      rw [hA2]
      nlinarith [sq_nonneg (v₀ * Real.sin (s * t) - v₁ / s * Real.cos (s * t))]
    calc v₀ * Real.cos (s * t) + v₁ * (Real.sin (s * t) / s)
        = v₀ * Real.cos (s * t) + v₁ / s * Real.sin (s * t) := by ring
      _ ≤ |v₀ * Real.cos (s * t) + v₁ / s * Real.sin (s * t)| := le_abs_self _
      _ ≤ A := by
        have := Real.abs_le_sqrt key
        rwa [Real.sqrt_sq hApos.le] at this
  · have hlt : v₀ ^ 2 < A ^ 2 := by
      rw [hA2]
      have := div_pos (pow_pos hv₁ 2) (pow_pos hs0 2)
      linarith
    obtain ⟨hlo, hhi⟩ := abs_lt_of_sq_lt_sq' hlt hApos.le
    have hx1 : v₀ / A < 1 := (div_lt_one hApos).2 hhi
    have hxm1 : -1 < v₀ / A := by
      rw [lt_div_iff₀ hApos]
      linarith
    have hθ0 : 0 < Real.arccos (v₀ / A) := Real.arccos_pos.2 hx1
    have hθπ : Real.arccos (v₀ / A) < π := Real.arccos_lt_pi.2 hxm1
    have hsθ : s * (Real.arccos (v₀ / A) / s) = Real.arccos (v₀ / A) :=
      mul_div_cancel₀ _ hs0.ne'
    have hsq : 1 - (v₀ / A) ^ 2 = (v₁ / s / A) ^ 2 := by
      linear_combination A⁻¹ ^ 2 * hA2 - (A * A⁻¹ + 1) * hAA
    have hsin : Real.sin (Real.arccos (v₀ / A)) = v₁ / s / A := by
      rw [Real.sin_arccos, hsq, Real.sqrt_sq (div_nonneg (div_nonneg hv₁.le hs0.le) hApos.le)]
    have hcos : Real.cos (Real.arccos (v₀ / A)) = v₀ / A :=
      Real.cos_arccos hxm1.le hx1.le
    refine ⟨Real.arccos (v₀ / A) / s, ⟨div_pos hθ0 hs0, div_lt_div_of_pos_right hθπ hs0⟩,
      ?_, ?_⟩
    · rw [hsθ, hcos, hsin]
      linear_combination (-(v₀ * v₁ * A⁻¹) * (s * s⁻¹ + 1)) * hss
    · rw [hsθ, hcos, hsin]
      linear_combination (-A⁻¹) * hA2 + A * hAA

private lemma mul_mem_Icc {s x : ℝ} (hs : 0 < s) (hx : x ∈ Icc 0 (π / s)) :
    s * x ∈ Icc 0 π :=
  ⟨mul_nonneg hs.le hx.1, by rw [mul_comm]; exact (le_div_iff₀ hs).1 hx.2⟩

private lemma mul_mem_Ioo {s x : ℝ} (hs : 0 < s) (hx : x ∈ Ioo 0 (π / s)) :
    s * x ∈ Ioo 0 π :=
  ⟨mul_pos hs hx.1, by rw [mul_comm]; exact (lt_div_iff₀ hs).1 hx.2⟩

/-- `C` is strictly decreasing on `[0, π/√k]` (`k > 0`), since `cos` is on `[0, π]`. -/
theorem rayCos_strictAntiOn {k : ℝ} (hk : 0 < k) :
    StrictAntiOn (rayCos k) (Icc 0 (π / Real.sqrt k)) := fun _ hx _ hy hxy =>
  Real.strictAntiOn_cos (mul_mem_Icc (Real.sqrt_pos.2 hk) hx)
    (mul_mem_Icc (Real.sqrt_pos.2 hk) hy) (mul_lt_mul_of_pos_left hxy (Real.sqrt_pos.2 hk))

/-- The value `C(r)` determines `r ∈ [0, π/√k]` (`k > 0`). -/
theorem rayCos_injOn {k : ℝ} (hk : 0 < k) :
    InjOn (rayCos k) (Icc 0 (π / Real.sqrt k)) :=
  (rayCos_strictAntiOn hk).injOn

/-- `S > 0` strictly between the poles: for `0 < r < π/√k` (`k > 0`). -/
theorem raySin_pos {k : ℝ} (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo 0 (π / Real.sqrt k)) :
    0 < raySin k r := by
  have h := mul_mem_Ioo (Real.sqrt_pos.2 hk) hr
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h.1 h.2) (Real.sqrt_pos.2 hk)

/-- Values at the poles (`k > 0`): `C(0) = 1`, `C(π/√k) = -1`, `S(0) = S(π/√k) = 0`. -/
theorem rayCos_ends {k : ℝ} (hk : 0 < k) :
    rayCos k 0 = 1 ∧ rayCos k (π / Real.sqrt k) = -1 ∧
      raySin k 0 = 0 ∧ raySin k (π / Real.sqrt k) = 0 := by
  have h : Real.sqrt k * (π / Real.sqrt k) = π := mul_div_cancel₀ π (Real.sqrt_pos.2 hk).ne'
  refine ⟨by simp [rayCos], ?_, by simp [raySin], ?_⟩
  · rw [rayCos, h, Real.cos_pi]
  · rw [raySin, h, Real.sin_pi, zero_div]

/-- If `J' = (S'/S) J = (C/S) J` at `r ∈ (0, π/√k)` (`k > 0`), then `(J/S)' = 0` at `r`:
`(S⁻¹ J)' = -C S⁻² J + S⁻¹ (C/S) J = 0`. The bound `S(r) > 0` makes `S⁻¹` differentiable. -/
theorem hasDerivAt_inv_raySin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) {J : ℝ → E} {r : ℝ} (hr : r ∈ Ioo 0 (π / Real.sqrt k))
    (hJ : HasDerivAt J ((rayCos k r / raySin k r) • J r) r) :
    HasDerivAt (fun t => (raySin k t)⁻¹ • J t) 0 r := by
  have h0 : (raySin k r)⁻¹ * (rayCos k r / raySin k r) + -rayCos k r / raySin k r ^ 2 = 0 := by
    ring
  convert ((hasDerivAt_raySin hk r).inv (raySin_pos hk hr).ne').smul hJ using 1
  rw [smul_smul, ← add_smul, Pi.inv_apply, h0, zero_smul]

/-- `J/S` is constant on `(0, π/√k)` when `J' = (C/S) J` there (`k > 0`): its derivative
vanishes on this interval, which is connected. -/
theorem inv_raySin_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) {J : ℝ → E}
    (hJ : ∀ r ∈ Ioo 0 (π / Real.sqrt k), HasDerivAt J ((rayCos k r / raySin k r) • J r) r)
    {r s : ℝ} (hr : r ∈ Ioo 0 (π / Real.sqrt k)) (hs : s ∈ Ioo 0 (π / Real.sqrt k)) :
    (raySin k r)⁻¹ • J r = (raySin k s)⁻¹ • J s :=
  IsOpen.is_const_of_deriv_eq_zero (f := fun t => (raySin k t)⁻¹ • J t) isOpen_Ioo
    isPreconnected_Ioo
    (fun x hx => (hasDerivAt_inv_raySin_smul hk hx (hJ x hx)).differentiableAt
      |>.differentiableWithinAt)
    (fun x hx => (hasDerivAt_inv_raySin_smul hk hx (hJ x hx)).deriv) hr hs

/-- The limit at the pole (`k > 0`): if `J(0) = 0` and `J'(0) = w`, then `J(r)/S(r) → w` as
`r → 0⁺`. Indeed `J(r)/S(r) = (S(r)/r)⁻¹ (J(r)/r)`, with `S(r)/r → S'(0) = 1` and
`J(r)/r → w`. -/
theorem tendsto_inv_raySin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) {J : ℝ → E} {w : E} (hJ0 : J 0 = 0) (hw : HasDerivAt J w 0) :
    Tendsto (fun r => (raySin k r)⁻¹ • J r) (𝓝[>] 0) (𝓝 w) := by
  obtain ⟨hC0, -, hS0, -⟩ := rayCos_ends hk
  have h1 := hw.tendsto_slope_zero_right
  have h2 := (hasDerivAt_raySin hk 0).tendsto_slope_zero_right
  have h3 := (h2.inv₀ (by rw [hC0]; exact one_ne_zero)).smul h1
  rw [hC0, inv_one, one_smul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
  simp only [zero_add, hS0, hJ0, sub_zero, smul_eq_mul]
  rw [smul_smul, mul_inv, inv_inv, mul_comm t, mul_assoc, mul_inv_cancel₀ ht0, mul_one]

/-- Separation of neighboring rays (`k > 0`). If `J' = (S'/S) J` on `(0, π/√k)`, `J(0) = 0`
and `J'(0) = w`, then `J(r) = S(r) w` and `‖J(r)‖ = S(r) ‖w‖` for `0 < r < π/√k`. The
constant value of `J/S` (from `inv_raySin_smul_eq`) equals its limit `w` at `0⁺`
(from `tendsto_inv_raySin_smul`), and `S(r) > 0` gives the norm. -/
theorem separation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℝ} (hk : 0 < k) {J : ℝ → E} {w : E}
    (hJ : ∀ r ∈ Ioo 0 (π / Real.sqrt k), HasDerivAt J ((rayCos k r / raySin k r) • J r) r)
    (hJ0 : J 0 = 0) (hw : HasDerivAt J w 0) :
    ∀ r ∈ Ioo 0 (π / Real.sqrt k), J r = raySin k r • w ∧ ‖J r‖ = raySin k r * ‖w‖ := by
  intro r hr
  have hL : (0 : ℝ) < π / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
  have hev : (fun t => (raySin k t)⁻¹ • J t) =ᶠ[𝓝[>] 0] fun _ => (raySin k r)⁻¹ • J r := by
    filter_upwards [Ioo_mem_nhdsGT hL] with t ht
    exact inv_raySin_smul_eq hk hJ ht hr
  have hc : Tendsto (fun t => (raySin k t)⁻¹ • J t) (𝓝[>] 0) (𝓝 ((raySin k r)⁻¹ • J r)) :=
    tendsto_const_nhds.congr' hev.symm
  have hwc := tendsto_nhds_unique (tendsto_inv_raySin_smul hk hJ0 hw) hc
  have hSr := raySin_pos hk hr
  have hJr : J r = raySin k r • w := by
    rw [hwc, smul_smul, mul_inv_cancel₀ hSr.ne', one_smul]
  exact ⟨hJr, by rw [hJr, norm_smul, Real.norm_of_nonneg hSr.le]⟩

private lemma hasDerivAt_div_self {a : ℝ} (r : ℝ) : HasDerivAt (fun t => t / a) (1 / a) r :=
  (hasDerivAt_id' r).div_const a

private lemma hasDerivAt_greatCircle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 < a) (e₁ e₂ : F) (r : ℝ) :
    HasDerivAt (greatCircle a e₁ e₂) (greatCircleVel a e₁ e₂ r) r := by
  have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have h1 : a * (-Real.sin (r / a) * (1 / a)) = -Real.sin (r / a) := by
    linear_combination (-Real.sin (r / a)) * ha'
  have h2 : a * (Real.cos (r / a) * (1 / a)) = Real.cos (r / a) := by
    linear_combination Real.cos (r / a) * ha'
  change HasDerivAt (fun t => a • (Real.cos (t / a) • e₁ + Real.sin (t / a) • e₂))
    ((-Real.sin (r / a)) • e₁ + Real.cos (r / a) • e₂) r
  convert ((((hasDerivAt_div_self r).cos).smul_const e₁).add
    (((hasDerivAt_div_self r).sin).smul_const e₂)).const_smul a using 1
  rw [smul_add, smul_smul, smul_smul, h1, h2]

private lemma hasDerivAt_greatCircleVel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 < a) (e₁ e₂ : F) (r : ℝ) :
    HasDerivAt (greatCircleVel a e₁ e₂) (-(1 / a ^ 2) • greatCircle a e₁ e₂ r) r := by
  have ha' : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have h3 : -(1 / a ^ 2) * a * Real.cos (r / a) = -(Real.cos (r / a) * (1 / a)) := by
    linear_combination (-Real.cos (r / a) * a⁻¹) * ha'
  have h4 : -(1 / a ^ 2) * a * Real.sin (r / a) = -Real.sin (r / a) * (1 / a) := by
    linear_combination (-Real.sin (r / a) * a⁻¹) * ha'
  change HasDerivAt (fun t => (-Real.sin (t / a)) • e₁ + Real.cos (t / a) • e₂)
    (-(1 / a ^ 2) • (a • (Real.cos (r / a) • e₁ + Real.sin (r / a) • e₂))) r
  convert (((hasDerivAt_div_self r).sin.neg).smul_const e₁).add
    (((hasDerivAt_div_self r).cos).smul_const e₂) using 1
  rw [smul_smul, smul_add, smul_smul, smul_smul, h3, h4]

/-- Radius test. For `a > 0` and orthonormal `e₁, e₂` in a real inner product space, the great
circle `γ = greatCircle a e₁ e₂` has velocity `greatCircleVel a e₁ e₂` of norm one and
`γ'' = -(1/a²) γ`. Orthonormality is used only for the unit speed. -/
theorem greatCircle_radius_test {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a : ℝ} (ha : 0 < a) {e₁ e₂ : F} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) (r : ℝ) :
    HasDerivAt (greatCircle a e₁ e₂) (greatCircleVel a e₁ e₂ r) r ∧
      ‖greatCircleVel a e₁ e₂ r‖ = 1 ∧
      HasDerivAt (greatCircleVel a e₁ e₂) (-(1 / a ^ 2) • greatCircle a e₁ e₂ r) r := by
  refine ⟨hasDerivAt_greatCircle ha e₁ e₂ r, ?_, hasDerivAt_greatCircleVel ha e₁ e₂ r⟩
  have hsq : ‖greatCircleVel a e₁ e₂ r‖ ^ 2 = 1 := by
    rw [greatCircleVel, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, h₁, h₂, h₁₂, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_one, mul_zero, add_zero, sq_abs, neg_sq]
    linarith [Real.sin_sq_add_cos_sq (r / a)]
  nlinarith [norm_nonneg (greatCircleVel a e₁ e₂ r)]

/-- For a continuous linear `ℓ` and `a > 0`, `v = ℓ ∘ γ` along the great circle has
`v' = ℓ(γ')` and `v'' = -(1/a²) v`: the coefficient `k = a⁻²` of the radius test. No
orthonormality is needed. -/
theorem linear_along_greatCircle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 < a) (e₁ e₂ : F) (ℓ : F →L[ℝ] ℝ) (r : ℝ) :
    HasDerivAt (fun t => ℓ (greatCircle a e₁ e₂ t)) (ℓ (greatCircleVel a e₁ e₂ r)) r ∧
      HasDerivAt (fun t => ℓ (greatCircleVel a e₁ e₂ t))
        (-(1 / a ^ 2) * ℓ (greatCircle a e₁ e₂ r)) r := by
  refine ⟨ℓ.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_greatCircle ha e₁ e₂ r), ?_⟩
  have h := ℓ.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_greatCircleVel ha e₁ e₂ r)
  rw [map_smul, smul_eq_mul] at h
  exact h

/-- Dimension one (`a > 0`): `r ↦ cos(a r)` has period `4π/a`, so it descends to the circle
`ℝ/(4π/a)ℤ`; the two rays from `0` reach `π/a` and `-π/a`, distinct points of that circle,
both with value `-1`. So the "two poles" are different points. -/
theorem dimension_one {a : ℝ} (ha : 0 < a) :
    Function.Periodic (fun r => Real.cos (a * r)) (4 * π / a) ∧
      ((π / a : ℝ) : AddCircle (4 * π / a)) ≠ ((-(π / a) : ℝ) : AddCircle (4 * π / a)) ∧
      Real.cos (a * (π / a)) = -1 ∧ Real.cos (a * -(π / a)) = -1 := by
  have h : a * (π / a) = π := mul_div_cancel₀ π ha.ne'
  have h4 : a * (4 * π / a) = 2 * π + 2 * π := by
    rw [mul_div_cancel₀ _ ha.ne']
    ring
  have hq : 0 < π / a := div_pos Real.pi_pos ha
  have hq4 : 4 * π / a = 4 * (π / a) := by ring
  have : Fact (0 < 4 * π / a) := ⟨by rw [hq4]; positivity⟩
  refine ⟨fun r => ?_, ?_, by rw [h, Real.cos_pi], by rw [mul_neg, h, Real.cos_neg, Real.cos_pi]⟩
  · change Real.cos (a * (r + 4 * π / a)) = Real.cos (a * r)
    rw [mul_add, h4, ← add_assoc, Real.cos_add_two_pi, Real.cos_add_two_pi]
  · rw [← AddCircle.coe_add_period (4 * π / a) (-(π / a))]
    intro hc
    have hx : π / a ∈ Ico (0 : ℝ) (0 + 4 * π / a) := ⟨hq.le, by rw [zero_add, hq4]; linarith⟩
    have hy : -(π / a) + 4 * π / a ∈ Ico (0 : ℝ) (0 + 4 * π / a) :=
      ⟨by rw [hq4]; linarith, by rw [zero_add, hq4]; linarith⟩
    rw [AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy, hq4] at hc
    linarith

end RicciFlow.Geometry.Comparison.ObataRayODE
