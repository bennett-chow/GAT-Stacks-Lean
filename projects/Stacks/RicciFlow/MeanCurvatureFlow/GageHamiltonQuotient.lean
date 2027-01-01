/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The calculus steps of the Gage–Hamilton curvature bound

Source: `threetheorems/mean-curvature-flow/curve-shortening-flow/convex.html`
(sections `#calculate`, `#quotient`, `#first`, `#bound`, `#size`, `#positive`, `#round`).

A closed strictly convex curve moving by curve shortening flow is parametrized by the angle
`α` of its outward normal. Its curvature `κ(α, t)` satisfies `κ_t = κ² (κ_αα + κ)`, and its
support function `p(α, t)` (relative to a fixed origin) satisfies `p_t = -κ` and
`p_αα + p = 1 / κ`. If a disk of radius `2h` about the origin stays inside the curve, then
`w := p - h ≥ h > 0`, and the Tso quotient `Q := κ / w` evolves by

  `Q_t = κ² Q_αα + (2 κ² p_α / w) Q_α + (2 - h κ) Q²`.

The reaction coefficient `2 - h κ` is the whole point: once `Q ≥ 3 / h²` it is `≤ -1`, so at
a new spatial maximum `Q_t ≤ -Q²`, and a one-variable comparison gives `Q(t₁) ≤ max{3/h², 2/t₁}`.

This file proves the calculus and algebra of that argument, each as a self-contained real
statement:

* `angle_product`: `(Q w)_αα + Q w = w Q_αα + 2 w_α Q_α + Q (w_αα + w)`;
* `quotient_hasDerivAt_time`: if `w_t = -κ` then `(κ / w)_t = κ_t / w + κ² / w²`;
* `quotient_reaction`: the cancellation producing the coefficient `2 - h κ`;
* `reaction_le`: `2 - h κ ≤ -1` once `Q ≥ 3 / h²` and `w ≥ h`;
* `le_one_div_of_deriv_le`, `le_max_of_deriv_le`: the scalar comparison `y' ≤ -y²`;
* `curvature_bound`: the final arithmetic `q κ ≤ max{24/δ², 4q²/t₁}`;
* `inradius`: the Bonnesen inner radius `q - √(q² - A/π) ≥ δ q`;
* `bump_hasDerivAt`, `bump_ratio_le`: the bump `(r² - z²)³` and the upper bound on
  `-f''/f - c f'/f`;
* `rescaled_area_hasDerivAt`: the rescaled area `a = A / q²` has `q² a_t = 2 (c a - π)`.

Not proved here: the existence and smoothness of the flow, the angle parametrization, the
maximum principle on the circle (which reduces the spatial maximum of `Q` to the scalar
comparison), Bonnesen's inequality, Gage's inequality and the convergence argument.
These are inputs from the page.
-/

namespace RicciFlow.MeanCurvatureFlow.GageHamilton

open Set

/-- **Product rule in the angle variable.** Write the curvature as `κ = Q w`, where `Q` is the
Tso quotient and `w = p - h` the shifted support function. If `Q` and `w` are differentiable
everywhere with derivatives `dQ` and `dw`, and these are differentiable at `α` with
derivatives `Q₂ = Q_αα(α)` and `w₂ = w_αα(α)`, then
`(κ_αα + κ)(α) = w Q_αα + 2 w_α Q_α + Q (w_αα + w)` at `α`.
With `w_αα + w = p_αα + p - h = 1/κ - h` this is the term `S` of `quotient_reaction`. -/
theorem angle_product (Q dQ w dw : ℝ → ℝ) (α Q₂ w₂ : ℝ)
    (hQ : ∀ x, HasDerivAt Q (dQ x) x) (hw : ∀ x, HasDerivAt w (dw x) x)
    (hdQ : HasDerivAt dQ Q₂ α) (hdw : HasDerivAt dw w₂ α) :
    deriv (deriv fun x => Q x * w x) α + Q α * w α =
      w α * Q₂ + 2 * dw α * dQ α + Q α * (w₂ + w α) := by
  have h1 : deriv (fun x => Q x * w x) = fun x => dQ x * w x + Q x * dw x :=
    funext fun x => ((hQ x).mul (hw x)).deriv
  have h2 : deriv (fun x => dQ x * w x + Q x * dw x) α =
      Q₂ * w α + dQ α * dw α + (dQ α * dw α + Q α * w₂) :=
    ((hdQ.mul (hw α)).add ((hQ α).mul hdw)).deriv
  rw [h1, h2]
  ring

/-- **Time derivative of the quotient.** Under curve shortening flow the support function
moves by `p_t = -κ`, so `w = p - h` (with `h` a constant) has `w_t = -κ`. Then the quotient
`Q = κ / w` has `Q_t = κ_t / w + κ² / w²` wherever `w ≠ 0`. -/
theorem quotient_hasDerivAt_time (κ w : ℝ → ℝ) (t κt : ℝ) (hκ : HasDerivAt κ κt t)
    (hw : HasDerivAt w (-κ t) t) (hw0 : w t ≠ 0) :
    HasDerivAt (fun s => κ s / w s) (κt / w t + κ t ^ 2 / w t ^ 2) t := by
  convert hκ.fun_div hw hw0 using 1
  field_simp
  ring

/-- **The cancellation in the evolution of `Q = κ / w`.** Pure algebra at one point. Put
`S := w Q_αα + 2 p_α Q_α + Q (1/κ - h)`, which is `κ_αα + κ` by `angle_product` (with
`w_α = p_α` and `w_αα + w = 1/κ - h`), and `κ_t := κ² S` (curve shortening flow in the angle
variable). Then the `Q_t` of `quotient_hasDerivAt_time` equals
`κ² Q_αα + (2 κ² p_α / w) Q_α + (2 - h κ) Q²`. The two zero-order terms `Q²` (one from
`κ² Q / (κ w)`, one from `κ² / w²`) combine to `2 Q²`; the subtraction of `h` contributes
`-h κ Q²`. Only `κ ≠ 0` and `w ≠ 0` are used. -/
theorem quotient_reaction (κ w h Qαα Qα pα : ℝ) (hκ : κ ≠ 0) (hw : w ≠ 0) :
    κ ^ 2 * (w * Qαα + 2 * pα * Qα + κ / w * (1 / κ - h)) / w + κ ^ 2 / w ^ 2 =
      κ ^ 2 * Qαα + 2 * κ ^ 2 * pα / w * Qα + (2 - h * κ) * (κ / w) ^ 2 := by
  field_simp
  ring

/-- **The reaction is negative at large values.** If `h > 0`, `w ≥ h`, `Q ≥ 3 / h²` and
`κ = Q w`, then `h κ ≥ h · (3/h²) · h = 3`, so the reaction coefficient satisfies
`2 - h κ ≤ -1` and the reaction term satisfies `(2 - h κ) Q² ≤ -Q²`. -/
theorem reaction_le (h w Q κ : ℝ) (hh : 0 < h) (hw : h ≤ w) (hQ : 3 / h ^ 2 ≤ Q)
    (hκ : κ = Q * w) : 2 - h * κ ≤ -1 ∧ (2 - h * κ) * Q ^ 2 ≤ -Q ^ 2 := by
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have h3 : 3 ≤ Q * h ^ 2 := (div_le_iff₀ (by positivity)).mp hQ
  have hκh : Q * h ≤ Q * w := mul_le_mul_of_nonneg_left hw hQ0.le
  have h1 : 2 - h * κ ≤ -1 := by
    rw [hκ]
    nlinarith [mul_le_mul_of_nonneg_left hκh hh.le]
  refine ⟨h1, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg Q)]

/-- **Scalar comparison.** If `y > 0` on `[t₀, t₁]`, `y` is continuous there, differentiable
on `(t₀, t₁)`, and `y' ≤ -y²` there, then `y(t₁) ≤ 1 / (t₁ - t₀)`, whatever `y(t₀)` is.
Proof: `g = 1 / y` has `g' = -y' / y² ≥ 1`, so by the mean value theorem
`g(t₁) ≥ g(t₀) + (t₁ - t₀) > t₁ - t₀`. -/
theorem le_one_div_of_deriv_le (y : ℝ → ℝ) (t₀ t₁ : ℝ) (ht : t₀ < t₁)
    (hc : ContinuousOn y (Icc t₀ t₁)) (hd : DifferentiableOn ℝ y (Ioo t₀ t₁))
    (hpos : ∀ s ∈ Icc t₀ t₁, 0 < y s) (hy : ∀ s ∈ Ioo t₀ t₁, deriv y s ≤ -y s ^ 2) :
    y t₁ ≤ 1 / (t₁ - t₀) := by
  have hne : ∀ s ∈ Icc t₀ t₁, y s ≠ 0 := fun s hs => (hpos s hs).ne'
  have hgc : ContinuousOn (fun s => (y s)⁻¹) (Icc t₀ t₁) := hc.fun_inv₀ hne
  have hgd : DifferentiableOn ℝ (fun s => (y s)⁻¹) (Ioo t₀ t₁) :=
    hd.fun_inv fun s hs => hne s (Ioo_subset_Icc_self hs)
  obtain ⟨c, hc', hcd⟩ := exists_deriv_eq_slope (fun s => (y s)⁻¹) ht hgc hgd
  have hyc : HasDerivAt y (deriv y c) c :=
    (hd.differentiableAt (isOpen_Ioo.mem_nhds hc')).hasDerivAt
  have hpc : 0 < y c := hpos c (Ioo_subset_Icc_self hc')
  rw [(hyc.fun_inv hpc.ne').deriv] at hcd
  have hg1 : 1 ≤ -deriv y c / y c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [hy c hc']
  have hslope : t₁ - t₀ ≤ (y t₁)⁻¹ - (y t₀)⁻¹ := by
    rw [hcd, le_div_iff₀ (sub_pos.2 ht)] at hg1
    linarith
  have h0 : 0 < (y t₀)⁻¹ := inv_pos.2 (hpos t₀ (left_mem_Icc.2 ht.le))
  have h1 : 0 < y t₁ := hpos t₁ (right_mem_Icc.2 ht.le)
  rw [le_div_iff₀ (sub_pos.2 ht)]
  calc y t₁ * (t₁ - t₀) ≤ y t₁ * (y t₁)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith) h1.le
    _ = 1 := mul_inv_cancel₀ h1.ne'

/-- **Scalar comparison above a threshold.** Suppose `y > 0` on `[t₀, t₁]`, continuous there
and differentiable on `(t₀, t₁)`, and `y' ≤ -y²` at every interior time where `y > M`.
Then `y(t₁) ≤ max{M, 1 / (t₁ - t₀)}`. If `y(t₁) > M`, either `y > M` on all of `[t₀, t₁]`
and `le_one_div_of_deriv_le` applies, or there is a last time `s₀` with `y(s₀) ≤ M`; after it
`y` decreases, so `y(t₁) ≤ y(s₀) ≤ M`, a contradiction. With `t₀ = t₁ / 2` and
`M = 3 / h²` this is the page's `Q(t₁) ≤ max{3/h², 2/t₁}`. -/
theorem le_max_of_deriv_le (y : ℝ → ℝ) (t₀ t₁ M : ℝ) (ht : t₀ < t₁)
    (hc : ContinuousOn y (Icc t₀ t₁)) (hd : DifferentiableOn ℝ y (Ioo t₀ t₁))
    (hpos : ∀ s ∈ Icc t₀ t₁, 0 < y s)
    (hy : ∀ s ∈ Ioo t₀ t₁, M < y s → deriv y s ≤ -y s ^ 2) :
    y t₁ ≤ max M (1 / (t₁ - t₀)) := by
  by_cases h1 : y t₁ ≤ M
  · exact le_max_of_le_left h1
  rw [not_le] at h1
  set S : Set ℝ := Icc t₀ t₁ ∩ y ⁻¹' Iic M with hSdef
  by_cases hS : S.Nonempty
  · exfalso
    have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hbdd : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
    have hmem : sSup S ∈ S := hSc.csSup_mem hS hbdd
    have hlt : sSup S < t₁ := by
      rcases lt_or_eq_of_le hmem.1.2 with h | h
      · exact h
      · have := hmem.2
        rw [h] at this
        exact absurd (show y t₁ ≤ M from this) (not_le.2 h1)
    have hab : ∀ x ∈ Ioo (sSup S) t₁, x ∈ Ioo t₀ t₁ ∧ M < y x := by
      intro x hx
      have hx0 : x ∈ Ioo t₀ t₁ := ⟨lt_of_le_of_lt hmem.1.1 hx.1, hx.2⟩
      refine ⟨hx0, ?_⟩
      by_contra hxM
      rw [not_lt] at hxM
      have : x ≤ sSup S := le_csSup hbdd ⟨Ioo_subset_Icc_self hx0, hxM⟩
      exact absurd hx.1 (not_lt.2 this)
    have hanti : AntitoneOn y (Icc (sSup S) t₁) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hc.mono (Icc_subset_Icc hmem.1.1 le_rfl))
      · rw [interior_Icc]
        exact hd.mono (Ioo_subset_Ioo hmem.1.1 le_rfl)
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨hx0, hxM⟩ := hab x hx
        nlinarith [hy x hx0 hxM, sq_nonneg (y x)]
    have := hanti (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt.le
    have h2 : y (sSup S) ≤ M := hmem.2
    linarith
  · refine le_max_of_le_right (le_one_div_of_deriv_le y t₀ t₁ ht hc hd hpos fun s hs => ?_)
    refine hy s hs ?_
    by_contra hsM
    rw [not_lt] at hsM
    exact hS ⟨s, Ioo_subset_Icc_self hs, hsM⟩

/-- **The final arithmetic of the curvature bound.** Let `q > 0` be the length scale and
`δ > 0` the relative inradius, and put `h := δ q / 2`. If `p - h ≤ 2 q`, `0 ≤ Q`,
`Q ≤ max{3/h², 2/t₁}` (the output of `le_max_of_deriv_le`) and `κ = Q (p - h)`, then
`q κ ≤ 2 q² Q ≤ max{6 q²/h², 4 q²/t₁} = max{24/δ², 4 q²/t₁}`. -/
theorem curvature_bound (q δ t₁ p Q κ : ℝ) (hq : 0 < q) (hδ : 0 < δ)
    (hp : p - δ * q / 2 ≤ 2 * q) (hQ : 0 ≤ Q) (hQM : Q ≤ max (3 / (δ * q / 2) ^ 2) (2 / t₁))
    (hκ : κ = Q * (p - δ * q / 2)) : q * κ ≤ max (24 / δ ^ 2) (4 * q ^ 2 / t₁) := by
  have hq2 : 0 ≤ 2 * q ^ 2 := by positivity
  have e1 : 2 * q ^ 2 * (3 / (δ * q / 2) ^ 2) = 24 / δ ^ 2 := by
    field_simp
    ring
  have e2 : 2 * q ^ 2 * (2 / t₁) = 4 * q ^ 2 / t₁ := by ring
  calc q * κ = q * Q * (p - δ * q / 2) := by rw [hκ]; ring
    _ ≤ q * Q * (2 * q) := mul_le_mul_of_nonneg_left hp (mul_nonneg hq.le hQ)
    _ = 2 * q ^ 2 * Q := by ring
    _ ≤ 2 * q ^ 2 * max (3 / (δ * q / 2) ^ 2) (2 / t₁) := mul_le_mul_of_nonneg_left hQM hq2
    _ = max (24 / δ ^ 2) (4 * q ^ 2 / t₁) := by rw [mul_max_of_nonneg _ _ hq2, e1, e2]

/-- **The inner radius from Bonnesen's inequality.** Let `q ≥ 0` be a length scale, `A = a q²`
the area with `a ≥ a₀ > 0`, and `δ := 1 - √(1 - a₀/π)`. Then `0 < δ ≤ 1` and the Bonnesen
inner radius `q - √(q² - A/π)` is at least `δ q`: indeed `√(q² - a q²/π) = q √(1 - a/π)` and
`√(1 - a/π) ≤ √(1 - a₀/π)`. The bound `a ≤ π` is not needed (the square root of a negative
number is `0` in Mathlib). Bonnesen's inequality itself is not proved here. -/
theorem inradius (q a₀ a : ℝ) (hq : 0 ≤ q) (ha₀ : 0 < a₀) (ha : a₀ ≤ a) :
    0 < 1 - Real.sqrt (1 - a₀ / Real.pi) ∧ 1 - Real.sqrt (1 - a₀ / Real.pi) ≤ 1 ∧
      (1 - Real.sqrt (1 - a₀ / Real.pi)) * q ≤
        q - Real.sqrt (q ^ 2 - a * q ^ 2 / Real.pi) := by
  have hπ := Real.pi_pos
  have hlt : Real.sqrt (1 - a₀ / Real.pi) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    have : 0 < a₀ / Real.pi := div_pos ha₀ hπ
    linarith
  refine ⟨by linarith, by linarith [Real.sqrt_nonneg (1 - a₀ / Real.pi)], ?_⟩
  have hs : Real.sqrt (q ^ 2 - a * q ^ 2 / Real.pi) = q * Real.sqrt (1 - a / Real.pi) := by
    rw [show q ^ 2 - a * q ^ 2 / Real.pi = q ^ 2 * (1 - a / Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq]
  have hmono : Real.sqrt (1 - a / Real.pi) ≤ Real.sqrt (1 - a₀ / Real.pi) := by
    apply Real.sqrt_le_sqrt
    have := div_le_div_of_nonneg_right ha hπ.le
    linarith
  rw [hs]
  nlinarith [mul_le_mul_of_nonneg_left hmono hq]

/-- **Derivatives of the bump.** For `f(z) = (r² - z²)³`:
`f'(z) = -6 z (r² - z²)²` and `f''(z) = -6 (r² - z²)² + 24 z² (r² - z²)`. -/
theorem bump_hasDerivAt (r z : ℝ) :
    HasDerivAt (fun x => (r ^ 2 - x ^ 2) ^ 3) (-6 * z * (r ^ 2 - z ^ 2) ^ 2) z ∧
      HasDerivAt (fun x => -6 * x * (r ^ 2 - x ^ 2) ^ 2)
        (-6 * (r ^ 2 - z ^ 2) ^ 2 + 24 * z ^ 2 * (r ^ 2 - z ^ 2)) z := by
  have hs : HasDerivAt (fun x => r ^ 2 - x ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_sub (r ^ 2)
  constructor
  · convert hs.fun_pow 3 using 1
    norm_num
    ring
  · convert ((hasDerivAt_id' z).const_mul (-6)).mul (hs.fun_pow 2) using 1
    norm_num
    ring

/-- **The bump ratio is bounded above.** For `f(z) = (r² - z²)³` on `|z| < r` and a drift
coefficient `|c| ≤ C`, write `ε = r² - z² > 0`. Using `bump_hasDerivAt`,
`-f''/f - c f'/f = 30/ε - 24 r²/ε² + 6 c z/ε ≤ (30 + 6 C r)/ε - 24 r²/ε²`, and the quadratic
`B u - 24 r² u²` in `u = 1/ε` is at most `B² / (96 r²)`. Here `B = 30 + 6 C r`. -/
theorem bump_ratio_le (r C z c : ℝ) (hz : |z| < r) (hc : |c| ≤ C) :
    -(-6 * (r ^ 2 - z ^ 2) ^ 2 + 24 * z ^ 2 * (r ^ 2 - z ^ 2)) / (r ^ 2 - z ^ 2) ^ 3 -
        c * (-6 * z * (r ^ 2 - z ^ 2) ^ 2) / (r ^ 2 - z ^ 2) ^ 3 ≤
      (30 + 6 * C * r) ^ 2 / (96 * r ^ 2) := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg z) hz
  have hC : 0 ≤ C := le_trans (abs_nonneg c) hc
  have hε : 0 < r ^ 2 - z ^ 2 := by
    nlinarith [sq_abs z, abs_nonneg z, mul_pos (sub_pos.2 hz) (by linarith [abs_nonneg z] :
      0 < r + |z|)]
  set u := (r ^ 2 - z ^ 2)⁻¹ with hudef
  have hu : 0 < u := inv_pos.2 hε
  have hεu : (r ^ 2 - z ^ 2) * u = 1 := mul_inv_cancel₀ hε.ne'
  have key : -(-6 * (r ^ 2 - z ^ 2) ^ 2 + 24 * z ^ 2 * (r ^ 2 - z ^ 2)) / (r ^ 2 - z ^ 2) ^ 3 -
      c * (-6 * z * (r ^ 2 - z ^ 2) ^ 2) / (r ^ 2 - z ^ 2) ^ 3 =
      6 * u - 24 * (z ^ 2 * u ^ 2) + 6 * (c * z) * u := by
    rw [hudef]
    field_simp
    ring
  have h2 : z ^ 2 * u ^ 2 = r ^ 2 * u ^ 2 - u := by linear_combination (-u) * hεu
  have hcz : c * z ≤ C * r :=
    calc c * z ≤ |c * z| := le_abs_self _
      _ = |c| * |z| := abs_mul c z
      _ ≤ C * r := mul_le_mul hc hz.le (abs_nonneg z) hC
  have h3 : c * z * u ≤ C * r * u := mul_le_mul_of_nonneg_right hcz hu.le
  rw [key, h2, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (30 + 6 * C * r - 48 * r ^ 2 * u), mul_pos hr hr]

/-- **The rescaled area.** Let `A(t)` be the enclosed area, `A_t = -2π` (curve shortening flow),
and `q(t) ≠ 0` a length scale with `q_t = -c / q`. Then `a = A / q²` has
`a_t = 2 (c a - π) / q²`, i.e. `q² a_t = 2 (c a - π)`. -/
theorem rescaled_area_hasDerivAt (A q : ℝ → ℝ) (c t : ℝ) (hA : HasDerivAt A (-2 * Real.pi) t)
    (hq : HasDerivAt q (-c / q t) t) (hq0 : q t ≠ 0) :
    HasDerivAt (fun s => A s / q s ^ 2) (2 * (c * (A t / q t ^ 2) - Real.pi) / q t ^ 2) t := by
  convert hA.fun_div (hq.fun_pow 2) (pow_ne_zero 2 hq0) using 1
  norm_num
  field_simp
  ring

end RicciFlow.MeanCurvatureFlow.GageHamilton
