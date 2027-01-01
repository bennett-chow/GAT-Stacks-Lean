/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.MeanValue

/-! # The pointwise algebra behind the potential and speed bounds of Kähler–Ricci flow

Source: Foundations, Kähler–Ricci flow, "The potential, its speed and the volume"
(`foundations/kahler-ricci-flow/potential-bounds.html`).

Let `ω = ω̂_t + dd^c ψ` solve the potential equation on a compact complex manifold of complex
dimension `n`, with `ψ(0) = 0` and speed `v = ∂_t ψ = 2 log(ωⁿ / Ω)`. Write `L = ∂_t - Δ_g`
for the heat operator of the evolving real metric and `β = ∂_t ω̂_t`. The page computes
`Lψ = v - 2n + 2 tr_ω ω̂_t` and `Lv = 2 tr_ω β`. Those calculations, the maximum principle
on the manifold and the simultaneous diagonalization of two Hermitian forms are **not proved
here**. This file proves the scalar steps that the page performs after them:

* `trace_weight_ge` (`#choose-weight`): with `A = (1 + B) / m`, the bounds `ω̂_t ≥ m ω₀` and
  `-B ω₀ ≤ β ≤ B ω₀`, read on diagonal entries, give `tr_ω (A ω̂_t ± β) ≥ tr_ω ω₀ = Σ 1/λᵢ`.
* `speed_le_at_max` (`#speed-signs`): at a positive-time space-time maximum of `v - Aψ`,
  `v ≤ 2n`.
* `speed_ge_at_min` (`#speed-signs`, `#exponential-floor`): at a positive-time space-time
  minimum of `v + Aψ`, where the inverse trace satisfies `K ≥ c e^{-v/(2n)}`, the speed obeys
  `v ≥ -2n max(1, 4An/c)`.

  The derivative tests behind these two bounds need positive time. If the extremum lies at
  time zero, the page uses the initial bound instead: there `ψ(0) = 0` and `v(0)` is the fixed
  initial speed (`#transfer`). The bound `v ≤ 2n` can fail at a time-zero maximum.
* `inverse_trace_ge_mean`, `inverse_trace_ge_exp` (`#inverse-volume`, `#means`): the
  arithmetic–geometric mean inequality `Σ 1/λᵢ ≥ n (∏ 1/λᵢ)^{1/n}` and its form
  `Σ 1/λᵢ ≥ n q₀^{1/n} e^{-v/(2n)}` after substituting the volume equation.
* `abs_speed_le_of_extrema` (`#transfer`): the bounds at the two extrema give `|v| ≤ C₁ + 2AP`
  everywhere.
* `abs_le_mul_of_abs_deriv_le` (`#potential`): the mean value bound `|y(T)| ≤ C T` for a
  function with `y(0) = 0` and `|y'| ≤ C`.
-/

namespace RicciFlow.Kahler.PotentialSpeedBounds

/-- **The weight `A = (1 + B)/m` (`#choose-weight`).** Work in an `ω₀`-unitary basis that
diagonalizes `ω`, with eigenvalues `λᵢ > 0` (`lam`). Let `wᵢ` and `bᵢ` be the diagonal entries
of `ω̂_t` and `β` in that basis. The hypotheses `m ≤ wᵢ` and `|bᵢ| ≤ B` are what
`ω̂_t ≥ m ω₀` and `-B ω₀ ≤ β ≤ B ω₀` give on diagonal entries (that reading is not proved here).
For a real form `α` with diagonal entries `αᵢ`, the trace `tr_ω α` is `Σ αᵢ / λᵢ`, and
`tr_ω ω₀ = Σ 1/λᵢ = K`. The conclusion is `tr_ω (A ω̂_t + β) ≥ K` and `tr_ω (A ω̂_t - β) ≥ K`.

The positivity `m > 0` and `wᵢ ≥ m` make `A wᵢ ≥ A m = 1 + B`; then `|bᵢ| ≤ B` leaves
`A wᵢ ± bᵢ ≥ 1`. Dividing by `λᵢ > 0` and summing gives the trace inequality. -/
theorem trace_weight_ge {n : ℕ} (m B : ℝ) (hm : 0 < m) (lam w b : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) (hw : ∀ i, m ≤ w i) (hb : ∀ i, |b i| ≤ B) :
    (∑ i, 1 / lam i) ≤ (∑ i, ((1 + B) / m * w i + b i) / lam i) ∧
      (∑ i, 1 / lam i) ≤ ∑ i, ((1 + B) / m * w i - b i) / lam i := by
  have key : ∀ i, 1 + |b i| ≤ (1 + B) / m * w i := by
    intro i
    have hB : 0 ≤ B := (abs_nonneg _).trans (hb i)
    have h1 : (1 + B) / m * m = 1 + B := div_mul_cancel₀ _ hm.ne'
    have h2 : (1 + B) / m * m ≤ (1 + B) / m * w i :=
      mul_le_mul_of_nonneg_left (hw i) (div_nonneg (by linarith) hm.le)
    linarith [hb i]
  constructor
  · refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (hlam i).le
    linarith [key i, neg_abs_le (b i)]
  · refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (hlam i).le
    linarith [key i, le_abs_self (b i)]

/-- **Upper bound for the speed at a maximum of `v - Aψ` (`#speed-signs`).** The reals are the
values at one point: `v` is the speed, `Lv` and `Lψ` are `L v` and `L ψ`, `trHat` is
`tr_ω ω̂_t` and `trβ` is `tr_ω β`. The hypotheses `hLψ`, `hLv` are the two heat equations of the
page; `trβ ≤ A trHat` is the weight inequality `tr_ω (A ω̂_t - β) ≥ 0`; and `0 ≤ Lv - A Lψ` is
the first and second derivative test at a positive-time maximum of `v - Aψ`.

The conclusion records `L(v - Aψ) = -Av + 2An - 2 tr_ω(A ω̂_t - β) ≤ -Av + 2An` and then,
using `A > 0`, the bound `v ≤ 2n` at that point. -/
theorem speed_le_at_max (n : ℕ) (A v Lv Lψ trHat trβ : ℝ) (hA : 0 < A)
    (hLψ : Lψ = v - 2 * (n : ℝ) + 2 * trHat) (hLv : Lv = 2 * trβ) (hweight : trβ ≤ A * trHat)
    (hmax : 0 ≤ Lv - A * Lψ) :
    Lv - A * Lψ ≤ -A * v + 2 * A * (n : ℝ) ∧ v ≤ 2 * (n : ℝ) := by
  have hid : Lv - A * Lψ = -A * v + 2 * A * (n : ℝ) - 2 * (A * trHat - trβ) := by
    rw [hLψ, hLv]; ring
  have h1 : Lv - A * Lψ ≤ -A * v + 2 * A * (n : ℝ) := by linarith
  refine ⟨h1, ?_⟩
  have h2 : 0 ≤ A * (2 * (n : ℝ) - v) := by linarith
  have h3 := (mul_nonneg_iff_of_pos_left hA).mp h2
  linarith

/-- **Lower bound for the speed at a minimum of `v + Aψ` (`#speed-signs`,
`#exponential-floor`).** Notation as in `speed_le_at_max`, and `K = tr_ω ω₀`. The hypothesis
`K ≤ A trHat + trβ` is the weight inequality `tr_ω (A ω̂_t + β) ≥ tr_ω ω₀`; the hypothesis
`c e^{-v/(2n)} ≤ K` is the inverse-volume bound (`inverse_trace_ge_exp`); `Lv + A Lψ ≤ 0` is the
derivative test at a positive-time minimum of `v + Aψ`.

The first conclusion is `L(v + Aψ) ≥ Av - 2An + 2K`, where the trace is kept rather than
dropped. The second is the lower bound `v ≥ -2n max(1, 4An/c)`. Proof of the second: if `v < 0`
put `x = -v/(2n) > 0`; then `0 ≥ -2An(x + 1) + 2c eˣ ≥ -2An(x + 1) + c x²` because
`eˣ ≥ 1 + x + x²/2`; for `x > 1` this forces `c x ≤ 4An`. No sign of `A` is assumed: if
`An < 0` the case `x > 1` cannot occur. -/
theorem speed_ge_at_min (n : ℕ) (hn : 0 < n) (A c v Lv Lψ trHat trβ K : ℝ) (hc : 0 < c)
    (hLψ : Lψ = v - 2 * (n : ℝ) + 2 * trHat) (hLv : Lv = 2 * trβ) (hweight : K ≤ A * trHat + trβ)
    (hK : c * Real.exp (-v / (2 * (n : ℝ))) ≤ K) (hmin : Lv + A * Lψ ≤ 0) :
    A * v - 2 * A * (n : ℝ) + 2 * K ≤ Lv + A * Lψ ∧
      -(2 * (n : ℝ) * max 1 (4 * A * (n : ℝ) / c)) ≤ v := by
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hid : Lv + A * Lψ = A * v - 2 * A * (n : ℝ) + 2 * (A * trHat + trβ) := by
    rw [hLψ, hLv]; ring
  have h1 : A * v - 2 * A * (n : ℝ) + 2 * K ≤ Lv + A * Lψ := by linarith
  refine ⟨h1, ?_⟩
  have hM : 1 ≤ max 1 (4 * A * (n : ℝ) / c) := le_max_left _ _
  rcases le_or_gt 0 v with hv | hv
  · have : 0 ≤ 2 * (n : ℝ) * max 1 (4 * A * (n : ℝ) / c) := by positivity
    linarith
  set x := -v / (2 * (n : ℝ)) with hx
  have hvx : v = -(2 * (n : ℝ) * x) := by rw [hx]; field_simp
  have hx0 : 0 < x := by rw [hx]; exact div_pos (by linarith) (by positivity)
  have hexp := Real.quadratic_le_exp_of_nonneg hx0.le
  -- `c x² ≤ 2An(x + 1)` from the minimum inequality and `eˣ ≥ 1 + x + x²/2`.
  have hcx : c * x ^ 2 ≤ 2 * (A * n) * (x + 1) := by
    have h2 : c * (1 + x + x ^ 2 / 2) ≤ c * Real.exp x := mul_le_mul_of_nonneg_left hexp hc.le
    have h3 : 0 ≤ c * (1 + x) := mul_nonneg hc.le (by linarith)
    rw [hvx] at h1
    nlinarith
  have hxle : x ≤ max 1 (4 * A * (n : ℝ) / c) := by
    rcases le_or_gt x 1 with hx1 | hx1
    · exact hx1.trans hM
    refine le_max_of_le_right ((le_div_iff₀ hc).mpr ?_)
    by_contra hcon
    have hlt : 4 * A * (n : ℝ) < c * x := by linarith [not_le.mp hcon]
    rcases le_or_gt 0 (A * n) with hAn | hAn
    · have h4 : 4 * A * (n : ℝ) * x < c * x * x := mul_lt_mul_of_pos_right hlt hx0
      have h5 : 0 ≤ 2 * (A * n) * (x - 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have h4 : 2 * (A * n) * (x + 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have h5 : 0 < c * x ^ 2 := by positivity
      linarith
  have h6 : 2 * (n : ℝ) * x ≤ 2 * (n : ℝ) * max 1 (4 * A * (n : ℝ) / c) :=
    mul_le_mul_of_nonneg_left hxle (by positivity)
  linarith

/-- **Arithmetic–geometric mean for the reciprocal eigenvalues (`#means`).** For positive reals
`λ₁, …, λₙ` (the eigenvalues of `ω` relative to `ω₀`), the inverse trace `K = Σ 1/λᵢ` is at least
`n` times the geometric mean `(∏ 1/λᵢ)^{1/n}`; the latter is `(ω₀ⁿ/ωⁿ)^{1/n}`. For `n = 0`
both sides are `0`. The positivity of the `λᵢ` is used: for `λ = (-1, -1)` the left side is `2`
and the right side is `-2`. -/
theorem inverse_trace_ge_mean {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) :
    (n : ℝ) * (∏ i, 1 / lam i) ^ (1 / (n : ℝ)) ≤ ∑ i, 1 / lam i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ => (1 : ℝ)) (fun i => 1 / lam i)
    (fun _ _ => zero_le_one) (by simp [hn]) (fun i _ => (one_div_pos.mpr (hlam i)).le)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [one_div]
  exact (le_div_iff₀' hN).mp h

/-- **Small volume forces a large inverse trace (`#inverse-volume`).** Let `λᵢ > 0` be the
eigenvalues of `ω` relative to `ω₀`, so `∏ λᵢ = ωⁿ/ω₀ⁿ`. The volume equation
`ωⁿ/ω₀ⁿ = e^{v/2} Ω/ω₀ⁿ` is the hypothesis `∏ λᵢ = e^{v/2} Q` with `Q = Ω/ω₀ⁿ` at the point.
The number `q₀ ≥ 0` with `q₀ Q ≤ 1` plays the role of `min_M ω₀ⁿ/Ω`. Then
`K = Σ 1/λᵢ ≥ c e^{-v/(2n)}` with `c = n q₀^{1/n}`.

Proof: `inverse_trace_ge_mean`, then `∏ 1/λᵢ = e^{-v/2} Q⁻¹`, so
`(∏ 1/λᵢ)^{1/n} = (Q⁻¹)^{1/n} e^{-v/(2n)}`, and `q₀ ≤ Q⁻¹`. -/
theorem inverse_trace_ge_exp {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) (v Q q₀ : ℝ)
    (hq₀ : 0 ≤ q₀) (hq₀Q : q₀ * Q ≤ 1) (hvol : (∏ i, lam i) = Real.exp (v / 2) * Q) :
    (n : ℝ) * q₀ ^ (1 / (n : ℝ)) * Real.exp (-v / (2 * (n : ℝ))) ≤ ∑ i, 1 / lam i := by
  have hmean := inverse_trace_ge_mean lam hlam
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hN : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hP : 0 < ∏ i, lam i := Finset.prod_pos fun i _ => hlam i
  have hQ : 0 < Q := by
    rw [hvol] at hP
    exact pos_of_mul_pos_right hP (Real.exp_pos _).le
  have hprod : (∏ i, 1 / lam i) = Real.exp (-v / 2) * Q⁻¹ := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, hvol, one_div, mul_inv, ← Real.exp_neg,
      neg_div]
  have hqQ : q₀ ≤ Q⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hQ).mpr hq₀Q
  have hroot : q₀ ^ (1 / (n : ℝ)) ≤ Q⁻¹ ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow hq₀ hqQ (by positivity)
  have he : Real.exp (-v / 2) ^ (1 / (n : ℝ)) = Real.exp (-v / (2 * (n : ℝ))) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  calc (n : ℝ) * q₀ ^ (1 / (n : ℝ)) * Real.exp (-v / (2 * (n : ℝ)))
      ≤ (n : ℝ) * Q⁻¹ ^ (1 / (n : ℝ)) * Real.exp (-v / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hN.le)
          (Real.exp_pos _).le
    _ = (n : ℝ) * (∏ i, 1 / lam i) ^ (1 / (n : ℝ)) := by
        rw [hprod, Real.mul_rpow (Real.exp_pos _).le (inv_nonneg.mpr hQ.le), he]
        ring
    _ ≤ ∑ i, 1 / lam i := hmean

/-- **Bounds everywhere from bounds at the two extrema (`#transfer`).** Let `X` be the space-time
cylinder, `v` the speed and `ψ` the potential, with `|ψ| ≤ P` and weight `A ≥ 0`. Suppose
`qmax` maximizes `v - Aψ`, `qmin` minimizes `v + Aψ`, and `v(qmax) ≤ C₁`, `-C₁ ≤ v(qmin)`.
Then `|v| ≤ C₁ + 2AP` at every point. The hypothesis `A ≥ 0` turns `|ψ| ≤ P` into
`|Aψ| ≤ AP`; one `AP` comes from the extremal point and one from the point `p`. -/
theorem abs_speed_le_of_extrema {X : Type*} (v ψ : X → ℝ) (A C₁ P : ℝ) (hA : 0 ≤ A)
    (hψ : ∀ p, |ψ p| ≤ P) (qmax qmin : X) (hmax : ∀ p, v p - A * ψ p ≤ v qmax - A * ψ qmax)
    (hmin : ∀ p, v qmin + A * ψ qmin ≤ v p + A * ψ p) (hvmax : v qmax ≤ C₁)
    (hvmin : -C₁ ≤ v qmin) : ∀ p, |v p| ≤ C₁ + 2 * A * P := by
  intro p
  have h1 := hmax p
  have h2 := hmin p
  have a1 := abs_le.mp (hψ p)
  have a2 := abs_le.mp (hψ qmax)
  have a3 := abs_le.mp (hψ qmin)
  have b1 := mul_le_mul_of_nonneg_left a1.1 hA
  have b2 := mul_le_mul_of_nonneg_left a1.2 hA
  have b3 := mul_le_mul_of_nonneg_left a2.1 hA
  have b4 := mul_le_mul_of_nonneg_left a3.1 hA
  rw [abs_le]
  constructor <;> linarith

/-- **Mean value bound (`#potential`).** If `y` is differentiable on `[0, T]` with derivative
`y'`, `|y'| ≤ C` there and `y(0) = 0`, then `|y(T)| ≤ C T`. Applied to `t ↦ ψ(x, t)` with
`y' = v` and `C = C₀ + ε` it gives `|ψ| ≤ (C₀ + ε) t` wherever the speed obeys `|v| ≤ C₀ + ε`;
the page instead obtains `|ψ| ≤ C₀ t` by a maximum principle applied to `ψ ∓ (C₀ + ε)t`
without a prior bound on `v`, and that argument is not proved here. -/
theorem abs_le_mul_of_abs_deriv_le (y y' : ℝ → ℝ) (C T : ℝ) (hT : 0 ≤ T)
    (hy : ∀ s ∈ Set.Icc 0 T, HasDerivAt y (y' s) s) (hC : ∀ s ∈ Set.Icc 0 T, |y' s| ≤ C)
    (h0 : y 0 = 0) : |y T| ≤ C * T := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := y) (a := 0) (b := T)
    (fun s hs => (hy s hs).hasDerivWithinAt)
    (fun s hs => (Real.norm_eq_abs (y' s)).trans_le (hC s (Set.Ico_subset_Icc_self hs)))
    T (Set.right_mem_Icc.mpr hT)
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h
  exact h

end RicciFlow.Kahler.PotentialSpeedBounds
