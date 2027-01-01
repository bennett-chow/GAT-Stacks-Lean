/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib

/-!
# Scalar steps in the power bound from a finite order of vanishing

Source: Differential Geometry Stacks Project, Geometric Analysis, Harmonic Maps,
"Finite order of vanishing and rates of convergence"
(`geometric-analysis/harmonic-maps/powers.html`).

The page considers a harmonic map heat flow `u(t)` converging to a harmonic map `f`. Its
notation: `a = ‖log_f u‖₂` is the `L²` distance to `f`, `G = E(u) - E(f) ≥ 0` is the energy
gap, `S = ‖∂ₜu‖₂` is the speed, and `h_W(s) = E(exp_f(sW))` is the energy along the geodesic
variation in the direction of a field `W`. If some derivative of `h_W` of order at most `p` is
nonzero at `0` for every tested direction, the page proves `a(t) ≤ C t^{-1/(p-2)}`.
The geometric part of that argument (the compactness of the unit null fields, the comparison
with `f`, convexity along geodesics, the Taylor remainder bound `|R_j| ≤ C a_j^{p+1}`) is
**not proved here**. This file proves the scalar steps on which it rests.

* `inv_pow_ge_of_cost` (section `#time`): let `T ≤ t`, let `a` be positive and continuous on
  `[T, t]` and differentiable on `(T, t)`, and suppose `a a' ≤ -c a^p` there (that is,
  `½(a²)' ≤ -c a^p`). With `p ≥ 2` and `m = p - 2`,
  `a(t)^{-m} ≥ a(T)^{-m} + m c (t - T)`, for any real `c`. Applied to `s ↦ a(-s)` on
  `[-t, -T]` with `c = -C`, it also gives the reverse bound
  `a(t)^{-m} ≤ a(T)^{-m} + m C (t - T)` from `a a' ≥ -C a^p`.
* `le_rpow_of_cost`, `le_mul_rpow_of_cost` (section `#time`): to drop the initial term and
  take the negative power, assume in addition **`p ≥ 3`, `c > 0` and `T < t`**; then
  `a(t) ≤ ((p - 2) c (t - T))^{-1/(p-2)}`. If moreover `T > 0` and `t ≥ 2T`,
  `a(t) ≤ ((p - 2) c / 2)^{-1/(p-2)} t^{-1/(p-2)}`. The extra hypotheses are needed: `a ≡ 1`
  with `p = 3`, `c = 0` on `[0, 1]` satisfies the differential inequality, while the right
  side would involve `0⁻¹`.
* `integral_one_sub_mul_eq`, `integral_one_sub_mul_abs_eq` (section `#cost`): Taylor's formula
  with integral remainder, `∫₀¹ (1 - s) H''(s) ds = H(1) - H(0) - H'(0)`; when `H'(0) = 0` and
  `H'' ≥ 0` this is `∫₀¹ (1 - s) |H''(s)| ds = H(1) - H(0)`, which is `G(t_j)` on the page.
* `hasDerivAt_comp_mul`, `mul_taylor_rescale` (fold-out `#polynomial` in section `#cost`): for
  `H(s) = h(a s)` one has `H''(s) = a² h''(a s)`, and `a²` times the Taylor polynomial of `h''`
  at `a s` is the polynomial `P_j(s) = ∑_{k=2}^p a^k h^{(k)}(0) s^{k-2} / (k - 2)!`.
* `exists_norm_le_integral` (fold-out `#norm` in section `#cost`): each coefficient of a
  polynomial of degree at most `d` is bounded by `C_d ∫₀¹ (1 - s) |P(s)| ds`.
* `trajectory_gradient_inequality` (fold-out `#gradient` in section `#time`): from `G ≤ a S`
  and `a ≤ (G / c)^{1/p}` follows `c^{1/p} G^{1-1/p} ≤ S`.
* `matching_bounds` (section `#match`): from `c a^p ≤ G ≤ a S` and `G + a S ≤ C a^p` follow
  `c a^{p-1} ≤ S ≤ C a^{p-1}` and `G ≤ C a^p`.
* `isLocalMin_monomial_iff`, `odd_monomial_both_signs` (fold-out `#odd-derivative` in item
  `#result`): `c s^j` with `c ≠ 0`, `j ≥ 1` has a local minimum at `0` exactly when `j` is even
  and `c > 0`; for odd `j` it takes both signs on every interval `(-ε, ε)`.

Adjacent work: the lower bound `a(t) ≥ (a(T)^{-2} + 2C(t - T))^{-1/2}` from `|a'| ≤ C a³`
(the case `p = 4` of the other side) and the case `p = 4` of the speed bound are the subject
of the separate submission `RicciFlow.Analysis.SlowDecayScalarSteps` (page
`geometric-analysis/harmonic-maps/slow.html`), which this file does not import.
-/

namespace RicciFlow.Analysis.FiniteOrderPowerBound

open Filter Topology

/-! ### From the energy cost to a power of time -/

/-- **Cost to time, integrated form** (section `#time`). Let `a` be positive and continuous on
`[T, t]`, with derivative `a'` on `(T, t)`, and suppose `a a' ≤ -c a^p` there (on the page this
is `½(a²)' ≤ -G ≤ -c a^p`, with `G` the energy gap). Then, with `m = p - 2`,
`a(t)^{-m} ≥ a(T)^{-m} + m c (t - T)`.

Proof: the derivative of `s ↦ a(s)^{-m}` is `-m a' a^{-(m+1)}`, and `a a' ≤ -c a^{m+2}` (divide
by `a^{m+2} > 0`) makes it at least `m c`; so `s ↦ a(s)^{-m} - m c s` is monotone on `[T, t]`.
The hypothesis `2 ≤ p` is needed: for `p = 1`, `c = -1` and `a ≡ 1` the conclusion fails. No
sign condition on `c` is needed. -/
theorem inv_pow_ge_of_cost (p : ℕ) (a a' : ℝ → ℝ) {T t c : ℝ} (hp : 2 ≤ p) (hTt : T ≤ t)
    (hcont : ContinuousOn a (Set.Icc T t)) (hderiv : ∀ s ∈ Set.Ioo T t, HasDerivAt a (a' s) s)
    (hpos : ∀ s ∈ Set.Icc T t, 0 < a s)
    (hcost : ∀ s ∈ Set.Ioo T t, a s * a' s ≤ -(c * a s ^ p)) :
    (a T ^ (p - 2))⁻¹ + ((p : ℝ) - 2) * c * (t - T) ≤ (a t ^ (p - 2))⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hmono : MonotoneOn (fun s => (a s ^ (j + 1))⁻¹ - s * (((j + 1 : ℕ) : ℝ) * c))
      (Set.Icc T t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc T t)
      (f' := fun s => -(((j + 1 : ℕ) : ℝ) * a s ^ j * a' s) / (a s ^ (j + 1)) ^ 2 -
        ((j + 1 : ℕ) : ℝ) * c) ?_ ?_ ?_
    · refine ((hcont.pow _).inv₀ fun s hs => (pow_pos (hpos s hs) _).ne').sub ?_
      exact continuousOn_id.mul continuousOn_const
    · intro x hx
      rw [interior_Icc] at hx
      have hax : 0 < a x := hpos x (Set.Ioo_subset_Icc_self hx)
      have h1 := (hderiv x hx).pow (j + 1)
      simp only [Nat.add_sub_cancel] at h1
      have h2 := (h1.inv (pow_pos hax _).ne').sub (hasDerivAt_mul_const
        (((j + 1 : ℕ) : ℝ) * c))
      exact h2.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hax : 0 < a x := hpos x (Set.Ioo_subset_Icc_self hx)
      have hc := hcost x hx
      have key : a x ^ j * a' x * a x ≤ -(c * a x ^ (2 * j + 2)) * a x := by
        calc a x ^ j * a' x * a x = a x ^ j * (a x * a' x) := by ring
          _ ≤ a x ^ j * (-(c * a x ^ (j + 1 + 2))) :=
            mul_le_mul_of_nonneg_left hc (pow_nonneg hax.le _)
          _ = -(c * a x ^ (2 * j + 2)) * a x := by ring
      have key' := le_of_mul_le_mul_right key hax
      rw [sub_nonneg, le_div_iff₀ (by positivity)]
      have hj : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left key' hj
      calc ((j + 1 : ℕ) : ℝ) * c * (a x ^ (j + 1)) ^ 2
          = -(((j + 1 : ℕ) : ℝ) * -(c * a x ^ (2 * j + 2))) := by ring
        _ ≤ -(((j + 1 : ℕ) : ℝ) * (a x ^ j * a' x)) := by linarith
        _ = -(((j + 1 : ℕ) : ℝ) * a x ^ j * a' x) := by ring
  have h := hmono ⟨le_rfl, hTt⟩ ⟨hTt, le_rfl⟩ hTt
  simp only at h
  push_cast at h ⊢
  linarith

/-- **Cost to time, power bound** (section `#time`). Under the hypotheses of
`inv_pow_ge_of_cost`, with `3 ≤ p`, `c > 0` and `T < t`,
`a(t) ≤ ((p - 2) c (t - T))^{-1/(p-2)}` (real power). This is the page's
`a(t) ≤ C t^{-1/(p-2)}` before the choice of the constant.

Proof: drop the positive term `a(T)^{-(p-2)}` from `inv_pow_ge_of_cost`, invert, and take the
`(p - 2)`-th root; `3 ≤ p` makes `p - 2 ≥ 1`, and `c > 0`, `T < t` make the base positive. -/
theorem le_rpow_of_cost (p : ℕ) (a a' : ℝ → ℝ) {T t c : ℝ} (hp : 3 ≤ p) (hc : 0 < c)
    (hTt : T < t) (hcont : ContinuousOn a (Set.Icc T t))
    (hderiv : ∀ s ∈ Set.Ioo T t, HasDerivAt a (a' s) s) (hpos : ∀ s ∈ Set.Icc T t, 0 < a s)
    (hcost : ∀ s ∈ Set.Ioo T t, a s * a' s ≤ -(c * a s ^ p)) :
    a t ≤ (((p : ℝ) - 2) * c * (t - T)) ^ (-1 / ((p : ℝ) - 2)) := by
  have h := inv_pow_ge_of_cost p a a' (by omega) hTt.le hcont hderiv hpos hcost
  have hn : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hn0 : (p - 2 : ℕ) ≠ 0 := by omega
  have hm : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have haT : 0 < a T := hpos T ⟨le_rfl, hTt.le⟩
  have hat : 0 < a t := hpos t ⟨hTt.le, le_rfl⟩
  set X := ((p : ℝ) - 2) * c * (t - T) with hX
  have hXpos : 0 < X := by have := sub_pos.mpr hTt; positivity
  have hle : X ≤ (a t ^ (p - 2))⁻¹ := by
    have : 0 < (a T ^ (p - 2))⁻¹ := by positivity
    linarith
  have hpow : a t ^ (p - 2) ≤ X⁻¹ := by
    rw [le_inv_comm₀ (pow_pos hat _) hXpos]; exact hle
  calc a t = (a t ^ (p - 2)) ^ (((p - 2 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hat.le hn0).symm
    _ ≤ (X⁻¹) ^ (((p - 2 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = X ^ (-1 / ((p : ℝ) - 2)) := by
        rw [Real.inv_rpow hXpos.le, ← Real.rpow_neg hXpos.le, hn, neg_div, one_div]

/-- **Cost to time, the page's form** (section `#time`). Under the hypotheses of
`le_rpow_of_cost`, if moreover `0 < T` and `2T ≤ t`, then
`a(t) ≤ ((p - 2) c / 2)^{-1/(p-2)} · t^{-1/(p-2)}`: the bound `a(t) ≤ C t^{-1/(p-2)}` with
`C = ((p - 2) c / 2)^{-1/(p-2)}`.

Proof: `t ≥ 2T` gives `t - T ≥ t / 2`; the power with negative exponent `-1/(p-2)` is
decreasing on positive reals. -/
theorem le_mul_rpow_of_cost (p : ℕ) (a a' : ℝ → ℝ) {T t c : ℝ} (hp : 3 ≤ p) (hc : 0 < c)
    (hT : 0 < T) (hTt : 2 * T ≤ t) (hcont : ContinuousOn a (Set.Icc T t))
    (hderiv : ∀ s ∈ Set.Ioo T t, HasDerivAt a (a' s) s) (hpos : ∀ s ∈ Set.Icc T t, 0 < a s)
    (hcost : ∀ s ∈ Set.Ioo T t, a s * a' s ≤ -(c * a s ^ p)) :
    a t ≤ (((p : ℝ) - 2) * c / 2) ^ (-1 / ((p : ℝ) - 2)) * t ^ (-1 / ((p : ℝ) - 2)) := by
  have hm : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h := le_rpow_of_cost p a a' hp hc (by linarith) hcont hderiv hpos hcost
  have hexp : -1 / ((p : ℝ) - 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hm.le
  have hmc : 0 < ((p : ℝ) - 2) * c := mul_pos hm hc
  have hx : 0 < ((p : ℝ) - 2) * c / 2 * t := by
    have : 0 < t := by linarith
    positivity
  have hxy : ((p : ℝ) - 2) * c / 2 * t ≤ ((p : ℝ) - 2) * c * (t - T) := by
    have : 0 ≤ ((p : ℝ) - 2) * c * (t / 2 - T) := mul_nonneg hmc.le (by linarith)
    nlinarith
  calc a t ≤ (((p : ℝ) - 2) * c * (t - T)) ^ (-1 / ((p : ℝ) - 2)) := h
    _ ≤ (((p : ℝ) - 2) * c / 2 * t) ^ (-1 / ((p : ℝ) - 2)) :=
        Real.rpow_le_rpow_of_nonpos hx hxy hexp
    _ = (((p : ℝ) - 2) * c / 2) ^ (-1 / ((p : ℝ) - 2)) * t ^ (-1 / ((p : ℝ) - 2)) :=
        Real.mul_rpow (by positivity) (by linarith)

/-! ### Taylor's formula with integral remainder and the rescaling -/

/-- **Taylor's formula with integral remainder at order two** (section `#cost`). If `H` has
derivative `H'` and `H'` has derivative `H''` at every point of `[0, 1]`, and `H''` is
integrable on `[0, 1]`, then `∫₀¹ (1 - s) H''(s) ds = H(1) - H(0) - H'(0)`.

Proof: `(1 - s) H'(s) + H(s)` is an antiderivative of `(1 - s) H''(s)`. -/
theorem integral_one_sub_mul_eq (H H' H'' : ℝ → ℝ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' s) s)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H' (H'' s) s)
    (hint : IntervalIntegrable H'' MeasureTheory.volume 0 1) :
    (∫ s in (0 : ℝ)..1, (1 - s) * H'' s) = H 1 - H 0 - H' 0 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (1 - s) * H' s + H s) ((1 - s) * H'' s) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have h := (((hasDerivAt_id s).const_sub 1).mul (hH' s hs)).add (hH s hs)
    convert h using 1
    · funext x; simp only [Pi.add_apply, Pi.mul_apply, id]
    · simp only [id]; ring
  have hi : IntervalIntegrable (fun s => (1 - s) * H'' s) MeasureTheory.volume 0 1 :=
    hint.continuousOn_mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

/-- **The cost integral** (section `#cost`, "Hence `∫₀¹(1 - s)|H_j''(s)| ds = G(t_j)`"). Under
the hypotheses of `integral_one_sub_mul_eq`, if moreover `H'(0) = 0` (harmonicity on the page)
and `H'' ≥ 0` on `[0, 1]` (geodesic convexity on the page), then
`∫₀¹ (1 - s) |H''(s)| ds = H(1) - H(0)`. On the page `H(s) = h_{Z_j}(a_j s)`, so
`H(1) - H(0) = E(u(t_j)) - E(f) = G(t_j)`. -/
theorem integral_one_sub_mul_abs_eq (H H' H'' : ℝ → ℝ)
    (hH : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' s) s)
    (hH' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H' (H'' s) s)
    (hint : IntervalIntegrable H'' MeasureTheory.volume 0 1) (h0 : H' 0 = 0)
    (hconv : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ H'' s) :
    (∫ s in (0 : ℝ)..1, (1 - s) * |H'' s|) = H 1 - H 0 := by
  have hcongr : Set.EqOn (fun s => (1 - s) * |H'' s|) (fun s => (1 - s) * H'' s)
      (Set.uIcc (0 : ℝ) 1) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [abs_of_nonneg (hconv s hs)]
  rw [intervalIntegral.integral_congr hcongr, integral_one_sub_mul_eq H H' H'' hH hH' hint, h0,
    sub_zero]

/-- **Rescaling the parameter** (fold-out `#polynomial` in section `#cost`). If `h` has
derivative `h'` and `h'` has derivative `h''` everywhere, then `H(s) = h(a s)` has
`H'(s) = a h'(a s)` and `H''(s) = a² h''(a s)` (two applications of the chain rule). -/
theorem hasDerivAt_comp_mul (h h' h'' : ℝ → ℝ) (a : ℝ) (hh : ∀ x, HasDerivAt h (h' x) x)
    (hh' : ∀ x, HasDerivAt h' (h'' x) x) (s : ℝ) :
    HasDerivAt (fun s => h (a * s)) (a * h' (a * s)) s ∧
      HasDerivAt (fun s => a * h' (a * s)) (a ^ 2 * h'' (a * s)) s := by
  have hlin : HasDerivAt (fun x => a * x) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  constructor
  · have h1 := (hh (a * s)).comp s hlin
    exact h1.congr_deriv (mul_comm _ _)
  · have h2 := ((hh' (a * s)).comp s hlin).const_mul a
    exact h2.congr_deriv (by ring)

/-- **The rescaled Taylor polynomial** (fold-out `#polynomial` in section `#cost`). For numbers
`d k` (on the page `d k = h^{(k)}(0)`), `a²` times the Taylor polynomial
`∑_{k=2}^p d_k (a s)^{k-2} / (k - 2)!` of `h''` evaluated at `a s` equals
`P(s) = ∑_{k=2}^p a^k d_k s^{k-2} / (k - 2)!`, the page's `P_j`. This is bookkeeping only. -/
theorem mul_taylor_rescale (p : ℕ) (d : ℕ → ℝ) (a s : ℝ) :
    a ^ 2 * (∑ k ∈ Finset.Icc 2 p, d k / ((k - 2).factorial : ℝ) * (a * s) ^ (k - 2)) =
      ∑ k ∈ Finset.Icc 2 p, a ^ k * d k / ((k - 2).factorial : ℝ) * s ^ (k - 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by have := (Finset.mem_Icc.mp hk).1; omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-! ### Coefficients from the weighted integral -/

/-- The weighted integral `N(v) = ∫₀¹ (1 - s) |∑ᵢ vᵢ sⁱ| ds` of the polynomial with
coefficient vector `v`. -/
noncomputable def weightedIntegral (d : ℕ) (v : Fin (d + 1) → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) * |∑ i, v i * s ^ (i : ℕ)|

/-- The weighted integral is nonnegative, since `1 - s ≥ 0` on `[0, 1]`. -/
theorem weightedIntegral_nonneg (d : ℕ) (v : Fin (d + 1) → ℝ) : 0 ≤ weightedIntegral d v :=
  intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    mul_nonneg (by linarith [hs.2]) (abs_nonneg _)

/-- The weighted integral depends continuously on the coefficient vector (the integrand is
jointly continuous). -/
theorem continuous_weightedIntegral (d : ℕ) : Continuous (weightedIntegral d) := by
  unfold weightedIntegral
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

/-- Homogeneity: scaling the coefficients by `r` scales the weighted integral by `|r|`. -/
theorem weightedIntegral_smul (d : ℕ) (r : ℝ) (v : Fin (d + 1) → ℝ) :
    weightedIntegral d (r • v) = |r| * weightedIntegral d v := by
  unfold weightedIntegral
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  have : ∑ i, (r • v) i * s ^ (i : ℕ) = r * ∑ i, v i * s ^ (i : ℕ) := by
    simp [Finset.mul_sum, mul_assoc]
  rw [this, abs_mul]
  ring

/-- A nonzero coefficient vector has positive weighted integral: the polynomial is nonzero, so
it has finitely many roots, and the integrand is positive off them on `(0, 1)`. -/
theorem weightedIntegral_pos (d : ℕ) {v : Fin (d + 1) → ℝ} (hv : v ≠ 0) :
    0 < weightedIntegral d v := by
  classical
  set P : Polynomial ℝ := ∑ i, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ) with hP
  have heval : ∀ s, P.eval s = ∑ i, v i * s ^ (i : ℕ) := by
    intro s; simp [hP, Polynomial.eval_finsetSum]
  have hP0 : P ≠ 0 := by
    intro h0
    apply hv
    funext j
    have hc : P.coeff (j : ℕ) = v j := by
      rw [hP, Polynomial.finsetSum_coeff]
      simp [Fin.val_inj]
    rw [h0, Polynomial.coeff_zero] at hc
    simp [← hc]
  have hfin := Polynomial.finite_setOfPred_isRoot hP0
  set f : ℝ → ℝ := fun s => (1 - s) * |∑ i, v i * s ^ (i : ℕ)| with hf
  have hfc : Continuous f := by fun_prop
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.uIoc 0 1)] f := by
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    exact mul_nonneg (by linarith [hs.2]) (abs_nonneg _)
  unfold weightedIntegral
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn
    (hfc.intervalIntegrable 0 1)]
  refine ⟨zero_lt_one, ?_⟩
  have hsub : Set.Ioo (0 : ℝ) 1 \ {x | Polynomial.IsRoot P x} ⊆
      Function.support f ∩ Set.Ioc 0 1 := by
    rintro s ⟨hs, hr⟩
    refine ⟨?_, Set.Ioo_subset_Ioc_self hs⟩
    simp only [Function.mem_support, hf]
    have h1 : 1 - s ≠ 0 := by linarith [hs.2]
    have h2 : ∑ i, v i * s ^ (i : ℕ) ≠ 0 := by
      intro h; exact hr (by simp [Polynomial.IsRoot, heval, h])
    exact mul_ne_zero h1 (abs_ne_zero.mpr h2)
  calc (0 : ENNReal) < MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) := by simp
    _ = MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 \ {x | Polynomial.IsRoot P x}) :=
        (MeasureTheory.measure_sdiff_null (hfin.measure_zero _)).symm
    _ ≤ _ := MeasureTheory.measure_mono hsub

/-- **Coefficients from the weighted integral** (fold-out `#norm` in section `#cost`). For each
degree bound `d` there is `C > 0` such that every polynomial `P(s) = ∑_{i ≤ d} vᵢ sⁱ` has
`max_i |vᵢ| ≤ C ∫₀¹ (1 - s) |P(s)| ds` (the norm on `Fin (d + 1) → ℝ` is the sup norm).

Proof, as on the page: the integral is continuous in `v` and positive on the compact unit
sphere (a nonzero polynomial has finitely many roots), so it has a positive minimum `μ` there;
`C = μ⁻¹`, and homogeneity `N(r v) = |r| N(v)` undoes the normalization. The absolute value is
essential: `1 - 3s` has `∫₀¹ (1 - s)(1 - 3s) ds = 0` (not proved here). -/
theorem exists_norm_le_integral (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Fin (d + 1) → ℝ,
      ‖v‖ ≤ C * ∫ s in (0 : ℝ)..1, (1 - s) * |∑ i, v i * s ^ (i : ℕ)| := by
  have hS : IsCompact (Metric.sphere (0 : Fin (d + 1) → ℝ) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Fin (d + 1) → ℝ) 1).Nonempty :=
    ⟨fun _ => 1, by simp⟩
  obtain ⟨v₀, hv₀, hmin⟩ :=
    hS.exists_isMinOn hne (continuous_weightedIntegral d).continuousOn
  have hv₀0 : v₀ ≠ 0 := by
    rintro rfl; simp at hv₀
  have hμ : 0 < weightedIntegral d v₀ := weightedIntegral_pos d hv₀0
  refine ⟨(weightedIntegral d v₀)⁻¹, inv_pos.mpr hμ, fun v => ?_⟩
  change ‖v‖ ≤ (weightedIntegral d v₀)⁻¹ * weightedIntegral d v
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using mul_nonneg (inv_pos.mpr hμ).le (weightedIntegral_nonneg d 0)
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Fin (d + 1) → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 : weightedIntegral d v₀ ≤ weightedIntegral d (‖v‖⁻¹ • v) := hmin hw
  rw [weightedIntegral_smul, abs_of_pos (inv_pos.mpr hr)] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hμ]
  have := mul_le_mul_of_nonneg_left h1 hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this

/-! ### The gradient inequality and the matching bounds -/

/-- **A gradient inequality along the trajectory** (fold-out `#gradient` in section `#time`).
With `G > 0` the energy gap, `S ≥ 0` the speed, `a` the distance and `c > 0`: if `G ≤ a S`
(convexity and Cauchy–Schwarz on the page) and `a ≤ (G / c)^{1/p}` (the lower bound
`G ≥ c a^p`), then `c^{1/p} G^{1-1/p} ≤ S`.

Proof: `G ≤ a S ≤ (G^{1/p} / c^{1/p}) S`; rearrange. Here `1 / (p : ℝ)` is Lean's real
division, so `p = 0` gives exponent `0` and the statement `G ≤ S`, still true. -/
theorem trajectory_gradient_inequality (p : ℕ) {G a S c : ℝ} (hG : 0 < G) (hc : 0 < c)
    (hS : 0 ≤ S) (hGS : G ≤ a * S) (ha : a ≤ (G / c) ^ (1 / (p : ℝ))) :
    c ^ (1 / (p : ℝ)) * G ^ (1 - 1 / (p : ℝ)) ≤ S := by
  set q : ℝ := 1 / (p : ℝ)
  have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  have hGq : 0 < G ^ q := Real.rpow_pos_of_pos hG q
  have h1 : G ≤ G ^ q / c ^ q * S := by
    calc G ≤ a * S := hGS
      _ ≤ (G / c) ^ q * S := mul_le_mul_of_nonneg_right ha hS
      _ = G ^ q / c ^ q * S := by rw [Real.div_rpow hG.le hc.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ hcq] at h1
  rw [Real.rpow_sub hG, Real.rpow_one, ← mul_div_assoc, div_le_iff₀ hGq]
  linarith [mul_comm G (c ^ q), mul_comm S (G ^ q)]

/-- **Matching powers** (section `#match`). Let `a > 0` and `1 ≤ p`. If `0 ≤ G`,
`c a^p ≤ G` (the lower bound from the finite order), `G ≤ a S` (convexity) and
`G + a S ≤ C a^p` (the comparison against the velocity), then
`c a^{p-1} ≤ S ≤ C a^{p-1}` and `G ≤ C a^p`: the gap and the speed are pinched between
multiples of `a^p` and `a^{p-1}`. `0 ≤ G` is used for `S ≤ C a^{p-1}` and `G ≤ C a^p`. -/
theorem matching_bounds (p : ℕ) {a c C G S : ℝ} (hp : 1 ≤ p) (ha : 0 < a) (hG : 0 ≤ G)
    (hcG : c * a ^ p ≤ G) (hGS : G ≤ a * S) (hup : G + a * S ≤ C * a ^ p) :
    c * a ^ (p - 1) ≤ S ∧ S ≤ C * a ^ (p - 1) ∧ G ≤ C * a ^ p := by
  have hpow : a ^ p = a * a ^ (p - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow] at hcG hup
  refine ⟨?_, ?_, ?_⟩
  · refine le_of_mul_le_mul_left ?_ ha
    linarith [mul_left_comm c a (a ^ (p - 1))]
  · refine le_of_mul_le_mul_left ?_ ha
    linarith [mul_left_comm C a (a ^ (p - 1))]
  · rw [hpow]; linarith

/-! ### Parity of the first nonzero derivative -/

/-- **An odd leading term changes sign** (fold-out `#odd-derivative`, after item `#result`). If
`c ≠ 0` and `j` is odd, then on every interval `(-ε, ε)` with `ε > 0` the monomial `c s^j` takes
a negative and a positive value (at `s = ±ε/2`). -/
theorem odd_monomial_both_signs {c ε : ℝ} {j : ℕ} (hc : c ≠ 0) (hj : Odd j) (hε : 0 < ε) :
    (∃ s ∈ Set.Ioo (-ε) ε, c * s ^ j < 0) ∧ (∃ s ∈ Set.Ioo (-ε) ε, 0 < c * s ^ j) := by
  have hp : 0 < (ε / 2) ^ j := pow_pos (by positivity) j
  have hm : (-(ε / 2)) ^ j = -(ε / 2) ^ j := hj.neg_pow _
  have h1 : ε / 2 ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have h2 : -(ε / 2) ∈ Set.Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hc with hc | hc
  · exact ⟨⟨ε / 2, h1, mul_neg_of_neg_of_pos hc hp⟩,
      ⟨-(ε / 2), h2, by rw [hm]; nlinarith⟩⟩
  · exact ⟨⟨-(ε / 2), h2, by rw [hm]; nlinarith⟩, ⟨ε / 2, h1, mul_pos hc hp⟩⟩

/-- **When a monomial has a minimum** (fold-out `#odd-derivative`, after item `#result`). For
`c ≠ 0` and `j ≥ 1`, the function `s ↦ c s^j` has a local minimum at `0` if and only if `j` is
even and `c > 0`. On the page this is why the first nonzero derivative at a minimum has even
order and positive sign. `j ≥ 1` is needed: for `j = 0` the function is constant. -/
theorem isLocalMin_monomial_iff {c : ℝ} {j : ℕ} (hc : c ≠ 0) (hj : 1 ≤ j) :
    (IsLocalMin (fun s : ℝ => c * s ^ j) 0 ↔ Even j ∧ 0 < c) := by
  have h0 : c * (0 : ℝ) ^ j = 0 := by rw [zero_pow (by omega), mul_zero]
  constructor
  · intro hmin
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hmin
    have hval : ∀ s : ℝ, |s| < ε → 0 ≤ c * s ^ j := by
      intro s hs
      have := hball (y := s) (by simpa [Real.dist_eq] using hs)
      simpa [h0] using this
    rcases Nat.even_or_odd j with he | ho
    · refine ⟨he, ?_⟩
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · exfalso
        have hp : 0 < (ε / 2) ^ j := pow_pos (by positivity) j
        have := hval (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
        nlinarith
      · exact hpos
    · exfalso
      obtain ⟨⟨s, hs, hneg⟩, -⟩ := odd_monomial_both_signs hc ho hε
      have := hval s (abs_lt.mpr hs)
      linarith
  · rintro ⟨he, hpos⟩
    refine Filter.Eventually.of_forall fun s => ?_
    change c * (0 : ℝ) ^ j ≤ c * s ^ j
    rw [h0]
    exact mul_nonneg hpos.le (he.pow_nonneg s)

end RicciFlow.Analysis.FiniteOrderPowerBound
