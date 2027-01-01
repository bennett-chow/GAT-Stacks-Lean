/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Angle travel and the scalar steps of the Li–Yau diameter bound

This file checks the one-variable steps of the lesson *Eigenfunction gradients and
diameter* (`geometric-analysis/harmonic-functions/diameter.html` of the Differential
Geometry Stacks Project). There `M` is a closed manifold with `Ric ≥ 0` and diameter
`D`, and `u` is an eigenfunction, `-Δu = λu` with `λ > 0`, normalized so that
`max u = 1` and `min u = -k` with `0 < k ≤ 1`. The geometric input (the Bochner
formula, the maximum principle and the restriction to a geodesic) is done on the page;
here we prove the real-variable inequalities that the argument then uses.

* `grad_eq_zero_of_max_test`. Put `F = |∇u|² + βu²` with `β > λ`, and take a maximum
  point of `F` with `q = |∇u|²` there. If `q = 0` we are done. Otherwise set
  `e₁ = ∇u/√q`. The first-order condition `0 = e₁F = 2√q (u₁₁ + βu)`, divided by `2√q`,
  gives `u₁₁ = -βu`. Bochner with `Ric ≥ 0` then gives
  `½ΔF ≥ u₁₁² - λ|∇u|² + β(|∇u|² - λu²) = (β - λ)F`. Since `½ΔF ≤ 0` at a maximum,
  the lemma yields `q = 0`, contradicting `q > 0`. So the gradient vanishes there.
  The split is needed: when `q = 0` the first-order condition says nothing about `u₁₁`.
  On the unit circle, `u = cos s` with `β > 1` makes `F = sin² s + β cos² s` maximal at
  `s = 0`, where `u'' = -1 ≠ -β = -βu`. The lemma is applied only in the branch `q > 0`.
* `centered_max_test`. After centering, `v = (2u - (1 - k))/(1 + k)` and
  `a = (1 - k)/(1 + k)` satisfy `Δv = -λ(v + a)`, and `|v| ≤ 1`. Put `G = |∇v|² + βv²`
  with `β > λ(1 + a)` and take a maximum point of `G`. If `|∇v| = 0` there, then
  `G = βv² ≤ β` because `|v| ≤ 1`. Otherwise the same first-order step gives
  `v₁₁ = -βv`, the test gives `½ΔG ≥ (β - λ)G - βλav`, and this forces `G ≤ β`
  because `v ≤ 1` and `a ≥ 0`. In both cases `G ≤ β` at the maximum.
* `arcsin_angle_travel`. If a function `g` on `[a, b]` (in the application,
  `u` along a unit-speed minimizing geodesic) has `g'² ≤ Λ(1 - g²)`, then the angle
  `arcsin g` moves by at most `√Λ (b - a)`. We never assume `|g| < 1`: as on the page
  we use `arcsin (g / c)` with `c > 1`, whose derivative is bounded by `√Λ`, estimate
  its total change by the mean value theorem, and only then let `c` decrease to `1`.
  The model `g = sin` on `[-π/2, π/2]` with `Λ = 1` gives equality.
* `half_pi_add_arcsin_le`. Joining a minimum `-k` to a maximum `1` along a path of
  length at most `D` gives `D√Λ ≥ π/2 + arcsin k`.
* `pi_sq_div_le_of_angle`. From `D√(λ(1 + a)) ≥ π` with `0 ≤ a ≤ 1` follows
  `λD² ≥ π²/(1 + a) ≥ π²/2`, the Li–Yau bound.
-/

namespace RicciFlow.Analysis.ArcsinAngle

open Filter Set Topology

/-- **Maximum test for `F = |∇u|² + βu²`.** The real numbers are the values at a maximum
point of `F`: `u` is the eigenfunction, `q = |∇u|² ≥ 0`, `u₁₁ = ∇²u(e₁, e₁)` with
`e₁ = ∇u/|∇u|`, `lam = λ ≥ 0` the eigenvalue, `β > λ`, and `halfLapF = ½ΔF`.
The lower bound for `halfLapF` is Bochner's formula with `Ric ≥ 0` and `|∇²u|² ≥ u₁₁²`;
`halfLapF ≤ 0` is the second-order condition at a maximum. Since the lower bound equals
`(β - λ)F` and `β - λ > 0`, `β ≥ 0`, the conclusion is `q = 0`.

The hypothesis `u₁₁ = -βu` needs `q > 0`. Then `e₁ = ∇u/√q` is defined, and the
first-order condition `0 = e₁F = 2√q (u₁₁ + βu)`, divided by `2√q`, gives it. At a
critical point of `u` there is no such identity: on the unit circle, `u = cos s` with
`β > 1` gives a maximum of `F` at `s = 0`, where `u'' = -1 ≠ -βu`. So the argument at a
maximum of `F` is: if `q = 0` we are done; if `q > 0`, this lemma gives `q = 0`, a
contradiction. -/
theorem grad_eq_zero_of_max_test {u q u₁₁ β lam halfLapF : ℝ} (hlam : 0 ≤ lam)
    (hβ : lam < β) (hq : 0 ≤ q) (hu : u₁₁ = -β * u)
    (hboch : u₁₁ ^ 2 - lam * q + β * (q - lam * u ^ 2) ≤ halfLapF)
    (hmax : halfLapF ≤ 0) : q = 0 := by
  have e : u₁₁ ^ 2 - lam * q + β * (q - lam * u ^ 2) = (β - lam) * (q + β * u ^ 2) := by
    subst hu; ring
  have h1 : q + β * u ^ 2 ≤ 0 := by
    by_contra h
    have := mul_pos (sub_pos.2 hβ) (lt_of_not_ge h)
    linarith
  have h2 : 0 ≤ β * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
  linarith

/-- **Maximum test after centering the range.** The values are taken at a maximum point of
`G = |∇v|² + βv²`, where `v` solves `Δv = -λ(v + a)`: `q = |∇v|²`, `v₁₁ = ∇²v(e₁, e₁)`,
`lam = λ > 0`, `a ≥ 0` the centering constant and `halfLapG = ½ΔG`. The hypotheses are:
`v₁₁ = -βv` (first-order condition), the Bochner lower bound
`½ΔG ≥ v₁₁² - λ|∇v|² + β(|∇v|² - λv² - λav)` (the last term comes from
`½Δv² = |∇v|² + vΔv`), and `½ΔG ≤ 0`. With `β > λ(1 + a)` and `v ≤ 1` (so that
`βλav ≤ βλa`) the conclusion is `G ≤ β` at the maximum.

As in `grad_eq_zero_of_max_test`, the identity `v₁₁ = -βv` comes from
`0 = e₁G = 2√q (v₁₁ + βv)` with `e₁ = ∇v/√q`, so it holds only when `q > 0`. The lemma
is used in that branch, where it needs only `v ≤ 1`. In the branch `q = 0` one argues
directly: `G = βv² ≤ β` because `|v| ≤ 1`. -/
theorem centered_max_test {v q v₁₁ a β lam halfLapG : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a)
    (hv : v ≤ 1) (hβ : lam * (1 + a) < β) (hv₁₁ : v₁₁ = -β * v)
    (hboch : v₁₁ ^ 2 - lam * q + β * (q - lam * v ^ 2 - lam * a * v) ≤ halfLapG)
    (hmax : halfLapG ≤ 0) : q + β * v ^ 2 ≤ β := by
  have e : v₁₁ ^ 2 - lam * q + β * (q - lam * v ^ 2 - lam * a * v)
      = (β - lam) * (q + β * v ^ 2) - β * lam * a * v := by
    subst hv₁₁; ring
  by_contra hG
  have hG' : β < q + β * v ^ 2 := lt_of_not_ge hG
  have hla : lam ≤ lam * (1 + a) := by nlinarith
  have hβpos : 0 < β := by linarith
  have h1 : 0 ≤ β * lam * a * (1 - v) :=
    mul_nonneg (mul_nonneg (mul_nonneg hβpos.le hlam.le) ha) (by linarith)
  have h2 : (β - lam) * β < (β - lam) * (q + β * v ^ 2) :=
    mul_lt_mul_of_pos_left hG' (by linarith)
  have h3 : 0 < β * (β - lam * (1 + a)) := mul_pos hβpos (by linarith)
  nlinarith

/-- The regularized angle `arcsin (g / c)`, `c > 1`, moves by at most `√Λ (b - a)`.
Here `|g| ≤ 1` on `(a, b)` follows from the slope bound since `Λ > 0`, so `g / c` stays in
`(-1, 1)`, where `arcsin` is differentiable with derivative `1/√(1 - x²)`. -/
theorem abs_arcsin_div_sub_le {g g' : ℝ → ℝ} {Λ a b c : ℝ} (hab : a < b) (hΛ : 0 < Λ)
    (hc : 1 < c) (hgc : ContinuousOn g (Icc a b))
    (hg : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hgrad : ∀ s ∈ Ioo a b, g' s ^ 2 ≤ Λ * (1 - g s ^ 2)) :
    |Real.arcsin (g b / c) - Real.arcsin (g a / c)| ≤ Real.sqrt Λ * (b - a) := by
  have hc0 : 0 < c := by linarith
  have hc2 : 1 < c ^ 2 := by nlinarith
  -- The slope bound forces `g² ≤ 1` inside, hence `(g / c)² < 1`.
  have hsq : ∀ s ∈ Ioo a b, (g s / c) ^ 2 < 1 := by
    intro s hs
    have h1 : 0 ≤ Λ * (1 - g s ^ 2) := (sq_nonneg _).trans (hgrad s hs)
    have h2 : g s ^ 2 ≤ 1 := by
      have := (mul_nonneg_iff_of_pos_left hΛ).1 h1
      linarith
    rw [div_pow, div_lt_one (by positivity)]
    linarith
  let f' : ℝ → ℝ := fun s => 1 / Real.sqrt (1 - (g s / c) ^ 2) * (g' s / c)
  have hfd : ∀ s ∈ Ioo a b, HasDerivAt (fun s => Real.arcsin (g s / c)) (f' s) s := by
    intro s hs
    have h := hsq s hs
    have hne1 : g s / c ≠ -1 := by
      intro he; rw [he] at h; norm_num at h
    have hne2 : g s / c ≠ 1 := by
      intro he; rw [he] at h; norm_num at h
    exact (Real.hasDerivAt_arcsin hne1 hne2).comp s ((hg s hs).div_const c)
  have hfc : ContinuousOn (fun s => Real.arcsin (g s / c)) (Icc a b) :=
    Real.continuous_arcsin.comp_continuousOn (hgc.div_const c)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ f' hab hfc hfd
  -- The derivative of the regularized angle is at most `√Λ` in absolute value.
  have hbound : |f' ξ| ≤ Real.sqrt Λ := by
    apply Real.abs_le_sqrt
    have hpos : 0 < 1 - (g ξ / c) ^ 2 := by linarith [hsq ξ hξ]
    have hid : (1 - (g ξ / c) ^ 2) * c ^ 2 = c ^ 2 - g ξ ^ 2 := by
      field_simp
    have hg2 := hgrad ξ hξ
    simp only [f']
    rw [mul_pow, div_pow 1, one_pow, Real.sq_sqrt hpos.le, one_div_mul_eq_div,
      div_le_iff₀ hpos]
    have hl : (g' ξ / c) ^ 2 * c ^ 2 = g' ξ ^ 2 := by field_simp
    have hr : Λ * (1 - (g ξ / c) ^ 2) * c ^ 2 = Λ * (c ^ 2 - g ξ ^ 2) := by
      rw [mul_assoc, hid]
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < c ^ 2)
    rw [hl, hr]
    nlinarith
  have hdiff : Real.arcsin (g b / c) - Real.arcsin (g a / c) = f' ξ * (b - a) := by
    rw [hslope]; field_simp [(sub_pos.2 hab).ne']
  rw [hdiff, abs_mul, abs_of_pos (sub_pos.2 hab)]
  exact mul_le_mul_of_nonneg_right hbound (sub_pos.2 hab).le

/-- **Angle travel.** Let `g` be continuous on `[a, b]` and differentiable on `(a, b)`
with `g'² ≤ Λ(1 - g²)` there, `Λ ≥ 0`. Then the angle `arcsin g` changes by at most
`√Λ (b - a)` between the endpoints. In the diameter argument `g = u ∘ γ` for a unit-speed
path `γ`, so `g'² ≤ |∇u|² ≤ λ(1 - u²)` by the one-point gradient estimate.

No bound `|g| < 1` is assumed; `arcsin` is not differentiable at `±1`. For `Λ > 0` we apply
the mean value theorem to `arcsin (g / c)`, `c > 1`, and pass to the limit `c → 1⁺` in the
difference of endpoint values (continuity of `arcsin`), never in a derivative. For `Λ = 0`
the slope vanishes and `g(a) = g(b)`. -/
theorem arcsin_angle_travel {g g' : ℝ → ℝ} {Λ a b : ℝ} (hab : a ≤ b) (hΛ : 0 ≤ Λ)
    (hgc : ContinuousOn g (Icc a b)) (hg : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hgrad : ∀ s ∈ Ioo a b, g' s ^ 2 ≤ Λ * (1 - g s ^ 2)) :
    |Real.arcsin (g b) - Real.arcsin (g a)| ≤ Real.sqrt Λ * (b - a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  rcases hΛ.eq_or_lt with rfl | hΛpos
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab hgc hg
    have h0 : g' ξ = 0 := by
      have := hgrad ξ hξ
      nlinarith [sq_nonneg (g' ξ)]
    have hba : g b = g a := by
      rw [h0, eq_comm, div_eq_zero_iff] at hslope
      rcases hslope with h | h <;> linarith
    simp [hba]
  · have hT : Tendsto (fun c : ℝ => |Real.arcsin (g b / c) - Real.arcsin (g a / c)|)
        (𝓝[>] 1) (𝓝 |Real.arcsin (g b) - Real.arcsin (g a)|) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have h : ContinuousAt (fun c : ℝ => |Real.arcsin (g b / c) - Real.arcsin (g a / c)|)
          1 := by
        fun_prop (disch := norm_num)
      simpa using h.tendsto
    exact le_of_tendsto hT (eventually_nhdsWithin_of_forall fun c hc =>
      abs_arcsin_div_sub_le hab hΛpos hc hgc hg hgrad)

/-- **From a minimum to a maximum.** If `g` runs from `g a = -k` to `g b = 1` over an
interval of length `b - a ≤ D`, with `g'² ≤ Λ(1 - g²)`, then `π/2 + arcsin k ≤ D√Λ`.
This is the page's bound `D√λ ≥ π/2 + arcsin k`; with `k = 1` the left side is `π`. -/
theorem half_pi_add_arcsin_le {g g' : ℝ → ℝ} {Λ a b k D : ℝ} (hab : a ≤ b) (hΛ : 0 ≤ Λ)
    (hgc : ContinuousOn g (Icc a b)) (hg : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s)
    (hgrad : ∀ s ∈ Ioo a b, g' s ^ 2 ≤ Λ * (1 - g s ^ 2))
    (hga : g a = -k) (hgb : g b = 1) (hD : b - a ≤ D) :
    Real.pi / 2 + Real.arcsin k ≤ D * Real.sqrt Λ := by
  have h := arcsin_angle_travel hab hΛ hgc hg hgrad
  rw [hga, hgb, Real.arcsin_one, Real.arcsin_neg, sub_neg_eq_add] at h
  calc Real.pi / 2 + Real.arcsin k ≤ Real.sqrt Λ * (b - a) := (le_abs_self _).trans h
    _ ≤ Real.sqrt Λ * D := mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _)
    _ = D * Real.sqrt Λ := mul_comm _ _

/-- **The Li–Yau constant.** If the centered angle argument gives `π ≤ D√(λ(1 + a))` with
centering constant `0 ≤ a ≤ 1`, then `λD² ≥ π²/(1 + a) ≥ π²/2`. No sign of `λ` or `D` is
assumed: the hypothesis forces `λ(1 + a) > 0` and `D > 0`, since `π > 0`. -/
theorem pi_sq_div_le_of_angle {lam a D : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (h : Real.pi ≤ D * Real.sqrt (lam * (1 + a))) :
    Real.pi ^ 2 / (1 + a) ≤ lam * D ^ 2 ∧ Real.pi ^ 2 / 2 ≤ lam * D ^ 2 := by
  have hpi := Real.pi_pos
  have hprod : 0 < lam * (1 + a) := by
    by_contra hn
    rw [Real.sqrt_eq_zero'.2 (le_of_not_gt hn), mul_zero] at h
    linarith
  have hsq : Real.sqrt (lam * (1 + a)) ^ 2 = lam * (1 + a) := Real.sq_sqrt hprod.le
  have h2 : Real.pi ^ 2 ≤ (D * Real.sqrt (lam * (1 + a))) ^ 2 :=
    pow_le_pow_left₀ hpi.le h 2
  have h3 : Real.pi ^ 2 ≤ lam * D ^ 2 * (1 + a) := by
    rw [mul_pow, hsq] at h2; linarith
  have h4 : Real.pi ^ 2 / (1 + a) ≤ lam * D ^ 2 := (div_le_iff₀ (by linarith)).2 h3
  refine ⟨h4, le_trans ?_ h4⟩
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

end RicciFlow.Analysis.ArcsinAngle
