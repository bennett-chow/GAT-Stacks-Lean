/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # An oscillating weight on the plane with no density at the origin

Source: "Monotonicity under integral curvature bounds",
<https://ricciflow.org/threetheorems/geometric-measure-theory/power-error.html>,
sections "What if curvature is tangential?", "Square integrable curvature with no density
at the origin", "Why is there no atom and why is the square integrable?" and "Why does the
full disk average follow the rim?".

On the unit disk put the multiplicity `θ(r) = 2 + sin(log L(r))`, where `L(r) = log(e/r)`
and `r` is the distance to the origin. Thus `1 ≤ θ ≤ 3`, and `L(r) = 1 - log r ≥ 1` for
`0 < r ≤ 1`. The weight is a component of J. Frehse's oscillating map for elliptic systems, as
given by Michael Taylor, *Nonlinear Elliptic Equations*, §12B, (12b.2), rescaled and shifted
to lie between one and three.

The page's density ratio is `D(R) = μ(B_R)/(π R²)`; polar coordinates and `r = R s` turn it
into `2 ∫₀¹ s θ(R s) ds`. Lean defines `diskAverage R` by this last integral. The polar
substitution is the page's and is not formalized here. This file proves:

* `θ'(r) = -cos(log L(r)) / (r L(r))`, so `r |θ'(r)| ≤ 1/L(r) ≤ 1`;
* `∫_ε^1 dr / (r L(r)²) = 1 - 1/L(ε)`, the scalar integral behind `∫ |H|² dμ < ∞`;
* `∫₀¹ s log(1/s) ds = 1/4`;
* `|θ(R s) - θ(R)| ≤ log(1/s)/L(R)`, from `L(R s) = L(R) + log(1/s)`, `log(1 + x) ≤ x` and
  `|sin a - sin b| ≤ |a - b|`;
* `|D(R) - θ(R)| ≤ 1/(2 L(R))`: the full disk average follows the rim value;
* `diskAverage R` has subsequential limits `3` and `1` as `R → 0`; via the page's identity
  `diskAverage R = μ(B_R)/(π R²)`, the density at the origin does not exist.

The varifold facts on the page (the first variation has no singular part, the mean
curvature is `H = ∇θ/θ`, and `∫ |H|² dμ ≤ 2π`) are not formalized here. Lean checks the scalar
ingredients and the oscillation of the disk average.
-/

namespace RicciFlow.Geometry.GMT.WeightedPlane

open Real Filter Topology MeasureTheory intervalIntegral

/-- The logarithmic scale `L(r) = log(e/r)`. For `0 < r ≤ 1` it equals `1 - log r ≥ 1`;
it tends to infinity as `r → 0`. -/
noncomputable def L (r : ℝ) : ℝ := Real.log (Real.exp 1 / r)

/-- The multiplicity `θ(r) = 2 + sin(log L(r))` at distance `r` from the origin. -/
noncomputable def theta (r : ℝ) : ℝ := 2 + Real.sin (Real.log (L r))

/-- The rescaled disk average `2 ∫₀¹ s θ(R s) ds`. On the page this equals the density ratio
`μ(B_R)/(π R²)` by polar coordinates and `r = R s`; that identity is not proved in Lean.
Meaningful for `0 < R < 1`. -/
noncomputable def diskAverage (R : ℝ) : ℝ := 2 * ∫ s in (0 : ℝ)..1, s * theta (R * s)

/-- For `r > 0`, `L(r) = 1 - log r`. -/
lemma L_eq {r : ℝ} (hr : 0 < r) : L r = 1 - Real.log r := by
  rw [L, Real.log_div (Real.exp_pos 1).ne' hr.ne', Real.log_exp]

/-- For `0 < r ≤ 1`, `L(r) ≥ 1`, because `log r ≤ 0`. -/
lemma one_le_L {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : 1 ≤ L r := by
  rw [L_eq hr]; linarith [Real.log_nonpos hr.le hr1]

/-- Scaling rule `L(R s) = L(R) + log(1/s)` for `R, s > 0`. -/
lemma L_mul {R s : ℝ} (hR : 0 < R) (hs : 0 < s) : L (R * s) = L R + Real.log (1 / s) := by
  rw [L_eq (mul_pos hR hs), L_eq hR, Real.log_mul hR.ne' hs.ne', one_div, Real.log_inv]
  ring

/-- Derivative of the scale: `L'(r) = -1/r` for `r > 0`. -/
lemma L_hasDerivAt {r : ℝ} (hr : 0 < r) : HasDerivAt L (-1 / r) r := by
  have h : HasDerivAt (fun x => 1 - Real.log x) (-1 / r) r := by
    simpa [neg_div] using (Real.hasDerivAt_log hr.ne').const_sub 1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with x hx using L_eq hx

/-- The multiplicity lies between one and three, since `-1 ≤ sin ≤ 1`. -/
theorem theta_mem : ∀ r : ℝ, 1 ≤ theta r ∧ theta r ≤ 3 := by
  intro r
  constructor <;> simp only [theta] <;>
    linarith [Real.neg_one_le_sin (Real.log (L r)), Real.sin_le_one (Real.log (L r))]

/-- Derivative of the multiplicity: `θ'(r) = -cos(log L(r)) / (r L(r))` for `0 < r < 1`.
The hypothesis `r < 1` gives `L(r) > 1 > 0`, so `log L` is differentiable at `r`. -/
theorem theta_hasDerivAt : ∀ r : ℝ, 0 < r → r < 1 →
    HasDerivAt theta (-Real.cos (Real.log (L r)) / (r * L r)) r := by
  intro r hr hr1
  have hL : 0 < L r := by linarith [one_le_L hr hr1.le]
  have h := (((L_hasDerivAt hr).log hL.ne').sin).const_add 2
  convert h using 1
  · rfl
  · field_simp

/-- The radial slope bound `r |θ'(r)| ≤ 1/L(r) ≤ 1` for `0 < r ≤ 1`; it uses `|cos| ≤ 1`
and `L(r) ≥ 1`. -/
theorem theta_slope : ∀ r : ℝ, 0 < r → r ≤ 1 →
    |(-Real.cos (Real.log (L r)) / (r * L r))| * r ≤ 1 / L r ∧ 1 / L r ≤ 1 := by
  intro r hr hr1
  have hL := one_le_L hr hr1
  have hL0 : 0 < L r := by linarith
  refine ⟨?_, by rw [div_le_one hL0]; exact hL⟩
  rw [abs_div, abs_neg, abs_of_pos (mul_pos hr hL0)]
  have : |Real.cos (Real.log (L r))| / (r * L r) * r = |Real.cos (Real.log (L r))| / L r := by
    field_simp
  rw [this]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hL0.le

/-- The tail integral `∫_ε^1 dr / (r L(r)²) = 1 - 1/L(ε)` for `0 < ε ≤ 1`, from the
antiderivative `1/L`, whose derivative is `1/(r L²)` because `L' = -1/r`. Letting `ε → 0`
(`L ε → ∞`) gives the page's `∫₀¹ dr/(r L²) = 1`; that limit is not stated in Lean. -/
theorem curvature_tail : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∫ r in ε..1, 1 / (r * L r ^ 2) = 1 - 1 / L ε := by
  intro ε hε hε1
  have hpos : ∀ x ∈ Set.Icc ε 1, 0 < x := fun x hx => hε.trans_le hx.1
  have hL : ∀ x ∈ Set.Icc ε 1, 1 ≤ L x := fun x hx => one_le_L (hpos x hx) hx.2
  have hcontL : ContinuousOn L (Set.Icc ε 1) := by
    intro x hx
    exact (L_hasDerivAt (hpos x hx)).continuousAt.continuousWithinAt
  have hL1 : L 1 = 1 := by simp [L]
  have hderiv : ∀ x ∈ Set.Ioo ε 1, HasDerivAt (fun x => 1 / L x) (1 / (x * L x ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := hε.trans hx.1
    have hLx : 0 < L x := by linarith [one_le_L hx0 hx.2.le]
    have h := ((L_hasDerivAt hx0).inv hLx.ne')
    simp only [one_div]
    convert h using 1
    field_simp
  have hcont : ContinuousOn (fun x => 1 / L x) (Set.Icc ε 1) :=
    continuousOn_const.div hcontL fun x hx => by linarith [hL x hx]
  have hint : IntervalIntegrable (fun x => 1 / (x * L x ^ 2)) volume ε 1 := by
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [Set.uIcc_of_le hε1]
    refine continuousOn_const.div (continuousOn_id.mul (hcontL.pow 2)) fun x hx => ?_
    have := hpos x hx; have := hL x hx; positivity
  rw [integral_eq_sub_of_hasDerivAt_of_le hε1 hcont hderiv hint, hL1, div_one]

/-- The integral `∫₀¹ s log(1/s) ds = 1/4`, from the antiderivative
`F(s) = (s²/2) log(1/s) + s²/4`, continuous at `0` with `F(0) = 0`. -/
theorem slog_integral : ∫ s in (0 : ℝ)..1, s * Real.log (1 / s) = 1 / 4 := by
  have hf : ∀ s : ℝ, s * Real.log (1 / s) = -(s * Real.log s) := by
    intro s; rw [one_div, Real.log_inv]; ring
  have hF : ∀ s : ℝ, (s ^ 2 / 2) * Real.log (1 / s) + s ^ 2 / 4
      = -(s * (s * Real.log s)) / 2 + s ^ 2 / 4 := by
    intro s; rw [one_div, Real.log_inv]; ring
  have hcont : ContinuousOn (fun s : ℝ => (s ^ 2 / 2) * Real.log (1 / s) + s ^ 2 / 4)
      (Set.Icc 0 1) := by
    simp only [hF]
    exact (by fun_prop : Continuous fun s : ℝ => s).continuousOn.mul
      Real.continuous_mul_log.continuousOn |>.neg.div_const 2 |>.add (by fun_prop)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt
      (fun s : ℝ => (s ^ 2 / 2) * Real.log (1 / s) + s ^ 2 / 4) (x * Real.log (1 / x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 : HasDerivAt (fun s : ℝ => 1 / s) (-(x ^ 2)⁻¹) x := by
      simpa [one_div] using hasDerivAt_inv hx0
    have h := (((hasDerivAt_pow 2 x).div_const 2).mul (h1.log (by positivity))).add
      ((hasDerivAt_pow 2 x).div_const 4)
    convert h using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun s : ℝ => s * Real.log (1 / s)) volume 0 1 := by
    simp only [hf]
    exact Real.continuous_mul_log.neg.intervalIntegrable 0 1
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  norm_num

/-- The phase estimate `|θ(R s) - θ(R)| ≤ log(1/s)/L(R)` for `0 < R < 1`, `0 < s ≤ 1`.
It combines `L(R s) = L(R) + log(1/s)`, `|sin a - sin b| ≤ |a - b|` and
`log(1 + x) ≤ x`; the hypothesis `s ≤ 1` makes `log(1/s) ≥ 0`. -/
theorem phase_lipschitz : ∀ R s : ℝ, 0 < R → R < 1 → 0 < s → s ≤ 1 →
    |theta (R * s) - theta R| ≤ Real.log (1 / s) / L R := by
  intro R s hR hR1 hs hs1
  have hL : 0 < L R := by linarith [one_le_L hR hR1.le]
  have ht : 0 ≤ Real.log (1 / s) := Real.log_nonneg (by rw [le_div_iff₀ hs]; linarith)
  have hsum : 0 < L R + Real.log (1 / s) := by linarith
  have hdiff : Real.log (L (R * s)) - Real.log (L R)
      = Real.log ((L R + Real.log (1 / s)) / L R) := by
    rw [L_mul hR hs, Real.log_div hsum.ne' hL.ne']
  have hq : 1 ≤ (L R + Real.log (1 / s)) / L R := by rw [le_div_iff₀ hL]; linarith
  have hup : Real.log ((L R + Real.log (1 / s)) / L R) ≤ Real.log (1 / s) / L R := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < (L R + Real.log (1 / s)) / L R)
    have e : (L R + Real.log (1 / s)) / L R - 1 = Real.log (1 / s) / L R := by
      field_simp; ring
    linarith
  have hnn : 0 ≤ Real.log ((L R + Real.log (1 / s)) / L R) := Real.log_nonneg hq
  calc |theta (R * s) - theta R|
      = |Real.sin (Real.log (L (R * s))) - Real.sin (Real.log (L R))| := by
        simp only [theta]; ring_nf
    _ ≤ |Real.log (L (R * s)) - Real.log (L R)| := Real.abs_sin_sub_sin_le _ _
    _ ≤ Real.log (1 / s) / L R := by rw [hdiff, abs_of_nonneg hnn]; exact hup

/-- The multiplicity is measurable (it is built from `log` and `sin`). -/
lemma measurable_theta : Measurable theta := by
  unfold theta L; fun_prop

/-- `s ↦ s θ(R s)` is integrable on `[0, 1]`: a continuous function times a bounded
measurable one. -/
lemma intervalIntegrable_s_theta (R : ℝ) :
    IntervalIntegrable (fun s => s * theta (R * s)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine Integrable.mul_bdd (c := 3) (continuous_id.integrableOn_Icc)
    ((measurable_theta.comp (measurable_const_mul R)).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun s => ?_
  have := theta_mem (R * s)
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- The disk average follows the rim value: `|D(R) - θ(R)| ≤ 1/(2 L(R))` for `0 < R < 1`.
Since `2 ∫₀¹ s ds = 1`, `D(R) - θ(R) = 2 ∫₀¹ s (θ(R s) - θ(R)) ds`; the phase estimate
`phase_lipschitz` and `∫₀¹ s log(1/s) ds = 1/4` bound it. -/
theorem disk_average_close : ∀ R : ℝ, 0 < R → R < 1 →
    |diskAverage R - theta R| ≤ 1 / (2 * L R) := by
  intro R hR hR1
  have hL : 0 < L R := by linarith [one_le_L hR hR1.le]
  have hI1 : IntervalIntegrable (fun s : ℝ => s * theta R) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  have hsplit : diskAverage R - theta R
      = 2 * ∫ s in (0 : ℝ)..1, (s * theta (R * s) - s * theta R) := by
    rw [integral_sub (intervalIntegrable_s_theta R) hI1, intervalIntegral.integral_mul_const,
      integral_id, diskAverage]
    ring
  have hbound : ‖∫ s in (0 : ℝ)..1, (s * theta (R * s) - s * theta R)‖
      ≤ ∫ s in (0 : ℝ)..1, s * Real.log (1 / s) / L R := by
    refine norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun s hs => ?_) ?_
    · rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hs.1, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (phase_lipschitz R s hR hR1 hs.1 hs.2) hs.1.le
    · have : IntervalIntegrable (fun s : ℝ => s * Real.log (1 / s)) volume 0 1 := by
        have hf : (fun s : ℝ => s * Real.log (1 / s)) = fun s => -(s * Real.log s) := by
          funext s; rw [one_div, Real.log_inv]; ring
        rw [hf]; exact Real.continuous_mul_log.neg.intervalIntegrable 0 1
      exact this.div_const _
  rw [intervalIntegral.integral_div, slog_integral, Real.norm_eq_abs] at hbound
  rw [hsplit, abs_mul, abs_two]
  calc 2 * |∫ s in (0 : ℝ)..1, (s * theta (R * s) - s * theta R)|
      ≤ 2 * (1 / 4 / L R) := by gcongr
    _ = 1 / (2 * L R) := by field_simp; norm_num

/-- Radii where the phase is prescribed: for `x > 0`, `R = e · exp(-exp x)` lies in `(0, 1)`,
`L(R) = exp x` and `θ(R) = 2 + sin x`. -/
lemma radius_of_phase {x : ℝ} (hx : 0 < x) :
    0 < Real.exp 1 * Real.exp (-Real.exp x) ∧ Real.exp 1 * Real.exp (-Real.exp x) < 1 ∧
      L (Real.exp 1 * Real.exp (-Real.exp x)) = Real.exp x ∧
      theta (Real.exp 1 * Real.exp (-Real.exp x)) = 2 + Real.sin x := by
  have hpos : 0 < Real.exp 1 * Real.exp (-Real.exp x) := by positivity
  have hLx : L (Real.exp 1 * Real.exp (-Real.exp x)) = Real.exp x := by
    rw [L_eq hpos, Real.log_mul (Real.exp_pos 1).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_exp]
    ring
  refine ⟨hpos, ?_, hLx, by rw [theta, hLx, Real.log_exp]⟩
  rw [← Real.exp_add]
  exact (Real.exp_lt_exp.2 (by linarith [Real.one_lt_exp_iff.2 hx])).trans_eq Real.exp_zero

/-- Along phases `x_k → ∞` with `sin x_k = c`, the radii `R_k = e · exp(-exp x_k)` tend to
`0` and the disk averages tend to `2 + c`, by `disk_average_close` and `L(R_k) = exp x_k`. -/
lemma tendsto_of_phase (x : ℕ → ℝ) (hx0 : ∀ k, 0 < x k) (hx : Tendsto x atTop atTop)
    (c : ℝ) (hc : ∀ k, Real.sin (x k) = c) :
    (∀ k, 0 < Real.exp 1 * Real.exp (-Real.exp (x k))) ∧
      Tendsto (fun k => Real.exp 1 * Real.exp (-Real.exp (x k))) atTop (𝓝 0) ∧
      Tendsto (fun k => diskAverage (Real.exp 1 * Real.exp (-Real.exp (x k)))) atTop
        (𝓝 (2 + c)) := by
  have hE : Tendsto (fun k => Real.exp (x k)) atTop atTop := Real.tendsto_exp_atTop.comp hx
  refine ⟨fun k => (radius_of_phase (hx0 k)).1, ?_, ?_⟩
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hE).const_mul (Real.exp 1)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun k => 1 / (2 * Real.exp (x k))) atTop (𝓝 0) := by
      refine (hE.const_mul_atTop two_pos).inv_tendsto_atTop.congr fun k => ?_
      simp [one_div]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hz
    obtain ⟨h0, h1, hL, hθ⟩ := radius_of_phase (hx0 k)
    have := disk_average_close _ h0 h1
    rw [Real.norm_eq_abs]; rwa [hL, hθ, hc k] at this

/-- No density at the origin: along `R_k = e · exp(-exp(π/2 + 2kπ))` the disk averages tend
to `3`, and along `R_k = e · exp(-exp(-π/2 + 2(k+1)π))` they tend to `1`; both sequences of
radii tend to `0`. By the page's identity `diskAverage R = μ(B_R)/(π R²)`, the density at the
origin does not exist. -/
theorem no_density :
    (∃ R : ℕ → ℝ, (∀ k, 0 < R k) ∧ Tendsto R atTop (𝓝 0) ∧
      Tendsto (fun k => diskAverage (R k)) atTop (𝓝 3)) ∧
    (∃ R : ℕ → ℝ, (∀ k, 0 < R k) ∧ Tendsto R atTop (𝓝 0) ∧
      Tendsto (fun k => diskAverage (R k)) atTop (𝓝 1)) := by
  have hlin : ∀ a : ℝ, Tendsto (fun k : ℕ => a + (k : ℝ) * (2 * π)) atTop atTop := fun a =>
    tendsto_atTop_add_const_left _ a
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  constructor
  · obtain ⟨h0, h1, h2⟩ := tendsto_of_phase (fun k : ℕ => π / 2 + (k : ℝ) * (2 * π))
      (fun k => by positivity) (hlin _) 1
      (fun k => by rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two])
    refine ⟨_, h0, h1, ?_⟩
    norm_num at h2 ⊢; exact h2
  · obtain ⟨h0, h1, h2⟩ := tendsto_of_phase
      (fun k : ℕ => -(π / 2) + ((k + 1 : ℕ) : ℝ) * (2 * π))
      (fun k => by push_cast; nlinarith [Real.pi_pos, (k.cast_nonneg : (0:ℝ) ≤ k)])
      ((hlin (-(π / 2) + 2 * π)).congr fun k => by push_cast; ring) (-1)
      (fun k => by rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two])
    refine ⟨_, h0, h1, ?_⟩
    norm_num at h2 ⊢; exact h2

end RicciFlow.Geometry.GMT.WeightedPlane
