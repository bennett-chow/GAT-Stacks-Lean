/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Path costs on the King–Rosenau sphere

Source: DG Stacks, `foundations/reduced-volume/rosenau-path.html`
(sections `#two-paths`, `#two-curvatures`, `#rosenau-observer-curvature`, `#costs`,
`#one-time`, `#proof-bound-cost-first-unit-travel`, `#trip-budget`).

The King–Rosenau solution of two-dimensional Ricci flow is the metric
`g = u(x, T) (dx² + dθ²)` on the cylinder `ℝ × (ℝ / 4πℤ)`, with angular period `4π` (closed up
to a sphere by its two poles `x = ±∞`), with conformal factor
`u(x, T) = sinh T / (cosh x + cosh T)`, `T > 0`. The period `4π` is forced at the poles: for
`x → ∞` put `r = e^{-x/2}`; then `g` is asymptotic to `8 sinh T (dr² + r² d(θ/2)²)`, so `θ/2`
must have period `2π`.
Here `T = -t` is backward time. For a surface `Ric = (R/2) g`, so the Ricci flow
`∂_t g = -2 Ric` reads `∂_t log u = -R`, that is `R = ∂_T log u`.
The circle `x = 0` is the *equator*; `x → ∞` is the *pole*.

This file checks the one-variable calculus that the page uses to compare two paths for
Perelman's reduced length `∫ √s (R + |γ'|²) ds`, with `s` the backward time measured from
`T = 1` (so `T = 1 + s`).

* **Curvature.** `R = ∂_T log u = coth T - sinh T/(cosh x + cosh T)
  = (1 + cosh x cosh T)/((cosh x + cosh T) sinh T)`; for `T > 0`, `0 < R ≤ coth T`, with
  `R = 1/sinh T` on the equator and `R → coth T` at the pole; `coth T > 1`.
* **Staying at the pole.** The normalized cost `(1/(2√τ)) ∫₀^τ √s coth(1 + s) ds` is at
  least `τ/3`, because `coth > 1` and `∫₀^τ √s ds = (2/3) τ^{3/2}`.
* **Equatorial tail.** For `s ≥ 0`, `1/sinh(1 + s) ≤ e^{-s}`; hence for `τ ≥ 1`,
  `∫₁^τ √s / sinh(1 + s) ds ≤ ∫₁^τ s e^{-s} ds ≤ 2/e`.
* **Trip budget.** `√u(x, 2) ≤ √(2 sinh 2) e^{-x/2}`, so the half meridian
  `x ∈ (0, ∞)` of the time-`T = 2` metric has length at most `D_m = 2√(2 sinh 2)`; and
  `(2/3)(coth 1 + D_m²) + 2/e < 24`.
* **Conclusion.** If the first-unit cost `C₀` is at most `(2/3)(coth 1 + D_m²)`, the
  normalized equatorial cost is `< 12/√τ` for `τ ≥ 1`; at `τ = 144` it is `< 1`, while
  staying at the pole costs at least `48`.

The bound on `C₀` itself (the page's estimate for the first unit of travel, which moves
from the pole to the equator) and the relation of these integrals to reduced length are
*not proved here*; `C₀` enters only as a hypothesis.
-/

namespace RicciFlow.Analysis.RosenauPathCost

open Real Set MeasureTheory Filter Topology

/-- The King–Rosenau conformal factor `u(x, T) = sinh T / (cosh x + cosh T)`: the metric is
`u (dx² + dθ²)` at backward time `T > 0`, with `θ` of period `4π`. It is positive for
`T > 0`. -/
noncomputable def u (x T : ℝ) : ℝ := Real.sinh T / (Real.cosh x + Real.cosh T)

/-- The scalar curvature of the King–Rosenau metric,
`R(x, T) = coth T - sinh T/(cosh x + cosh T)`, which is `∂_T log u`
(`hasDerivAt_log_u`); with this sign the round sphere has `R > 0`. -/
noncomputable def R (x T : ℝ) : ℝ :=
  Real.cosh T / Real.sinh T - Real.sinh T / (Real.cosh x + Real.cosh T)

private lemma cosh_add_cosh_pos (x T : ℝ) : 0 < Real.cosh x + Real.cosh T :=
  add_pos (Real.cosh_pos x) (Real.cosh_pos T)

/-- `R = ∂_T log u`: for `T > 0`, `T ↦ log u(x, T)` has derivative `R(x, T)`. This is the
Ricci flow equation `∂_t g = -R g` in backward time `T = -t`. The hypothesis `T > 0` makes
`sinh T > 0`, so that `u > 0` and the logarithm is differentiable. -/
theorem hasDerivAt_log_u (x T : ℝ) (hT : 0 < T) :
    HasDerivAt (fun T' => Real.log (u x T')) (R x T) T := by
  have hs : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  have hc := cosh_add_cosh_pos x T
  have h1 : HasDerivAt (fun T' => Real.sinh T' / (Real.cosh x + Real.cosh T'))
      ((Real.cosh T * (Real.cosh x + Real.cosh T) - Real.sinh T * Real.sinh T) /
        (Real.cosh x + Real.cosh T) ^ 2) T :=
    (Real.hasDerivAt_sinh T).div ((Real.hasDerivAt_cosh T).const_add _) hc.ne'
  have h2 := h1.log (div_pos hs hc).ne'
  refine h2.congr_deriv ?_
  have hs' := hs.ne'
  unfold R
  field_simp

/-- Closed form of the curvature:
`R(x, T) = (1 + cosh x cosh T)/((cosh x + cosh T) sinh T)`, from `cosh² T - sinh² T = 1`.
(It holds for every `T`; at `T = 0` both sides are `0` by Lean's convention `a/0 = 0`.) -/
theorem R_eq (x T : ℝ) :
    R x T = (1 + Real.cosh x * Real.cosh T) / ((Real.cosh x + Real.cosh T) * Real.sinh T) := by
  have hc := cosh_add_cosh_pos x T
  unfold R
  rcases eq_or_ne (Real.sinh T) 0 with h | h
  · simp [h]
  · rw [div_sub_div _ _ h hc.ne', mul_comm (Real.sinh T) (Real.cosh x + Real.cosh T)]
    congr 1
    linear_combination Real.cosh_sq T

/-- For `T > 0` the curvature is positive and at most `coth T`:
`0 < R(x, T) ≤ cosh T / sinh T`. Positivity uses the closed form `R_eq` and `sinh T > 0`;
the upper bound drops the positive term `sinh T/(cosh x + cosh T)`. -/
theorem R_pos_and_le (x T : ℝ) (hT : 0 < T) :
    0 < R x T ∧ R x T ≤ Real.cosh T / Real.sinh T := by
  have hs : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  have hc := cosh_add_cosh_pos x T
  refine ⟨?_, ?_⟩
  · rw [R_eq]
    have := Real.cosh_pos x
    have := Real.cosh_pos T
    positivity
  · unfold R
    have : 0 < Real.sinh T / (Real.cosh x + Real.cosh T) := div_pos hs hc
    linarith

/-- On the equator `x = 0` the curvature is `R(0, T) = 1/sinh T`. -/
theorem R_zero_left (T : ℝ) : R 0 T = 1 / Real.sinh T := by
  have hne : 1 + Real.cosh T ≠ 0 := by
    have := Real.cosh_pos T
    positivity
  rw [R_eq, Real.cosh_zero, one_mul, ← mul_div_mul_left 1 (Real.sinh T) hne, mul_one]

/-- At the pole the curvature tends to `coth T`: `R(x, T) → cosh T / sinh T` as `x → ∞`,
because `cosh x → ∞` kills the term `sinh T/(cosh x + cosh T)`. -/
theorem tendsto_R_atTop (T : ℝ) :
    Tendsto (fun x => R x T) atTop (𝓝 (Real.cosh T / Real.sinh T)) := by
  have hlow : ∀ x, (x + 1) / 2 + Real.cosh T ≤ Real.cosh x + Real.cosh T := by
    intro x
    have h1 := Real.add_one_le_exp x
    have h2 := Real.exp_pos (-x)
    rw [Real.cosh_eq x]
    linarith
  have hlin : Tendsto (fun x : ℝ => (x + 1) / 2 + Real.cosh T) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const (by norm_num))
  have hden : Tendsto (fun x => Real.cosh x + Real.cosh T) atTop atTop :=
    tendsto_atTop_mono hlow hlin
  have h0 : Tendsto (fun x => Real.sinh T / (Real.cosh x + Real.cosh T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa [R] using (tendsto_const_nhds (x := Real.cosh T / Real.sinh T)).sub h0

/-- For `T > 0`, `coth T = cosh T / sinh T > 1`, since `sinh T < cosh T` and `sinh T > 0`. -/
theorem one_lt_coth (T : ℝ) (hT : 0 < T) : 1 < Real.cosh T / Real.sinh T := by
  have hs : 0 < Real.sinh T := Real.sinh_pos_iff.mpr hT
  rw [lt_div_iff₀ hs, one_mul]
  exact Real.sinh_lt_cosh T

/-- `∫₀^τ √s ds = (2/3) τ √τ` for `τ ≥ 0`, from the antiderivative `(2/3) s √s`. -/
private lemma integral_sqrt (τ : ℝ) (hτ : 0 ≤ τ) :
    ∫ s in (0 : ℝ)..τ, Real.sqrt s = 2 / 3 * τ * Real.sqrt τ := by
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) τ,
      HasDerivAt (fun s => 2 / 3 * s * Real.sqrt s) (Real.sqrt s) s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have h : HasDerivAt (fun s => 2 / 3 * s * Real.sqrt s)
        (2 / 3 * 1 * Real.sqrt s + 2 / 3 * s * (1 / (2 * Real.sqrt s))) s :=
      ((hasDerivAt_id s).const_mul (2 / 3 : ℝ)).mul (Real.hasDerivAt_sqrt hs0.ne')
    refine h.congr_deriv ?_
    calc 2 / 3 * 1 * Real.sqrt s + 2 / 3 * s * (1 / (2 * Real.sqrt s))
        = 2 / 3 * Real.sqrt s + 1 / 3 * (s / Real.sqrt s) := by ring
      _ = Real.sqrt s := by rw [Real.div_sqrt]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ (by fun_prop) hderiv
    (Real.continuous_sqrt.intervalIntegrable _ _)]
  simp

/-- Staying at the pole is expensive: for `τ > 0`, the normalized cost of the stationary
path at the pole, `(1/(2√τ)) ∫₀^τ √s coth(1 + s) ds` (pole curvature `coth(1 + s)` at
backward time `T = 1 + s`, no kinetic term), is at least `τ/3`. The integrand is at least
`√s` because `coth(1 + s) > 1` (`one_lt_coth`), and `∫₀^τ √s ds = (2/3) τ^{3/2}`. -/
theorem stay_cost_ge (τ : ℝ) (hτ : 0 < τ) :
    τ / 3 ≤
      1 / (2 * Real.sqrt τ) *
        ∫ s in (0 : ℝ)..τ, Real.sqrt s * (Real.cosh (1 + s) / Real.sinh (1 + s)) := by
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hcont : ContinuousOn (fun s => Real.sqrt s * (Real.cosh (1 + s) / Real.sinh (1 + s)))
      (uIcc 0 τ) := by
    refine Real.continuous_sqrt.continuousOn.mul (ContinuousOn.div (by fun_prop)
      (by fun_prop) fun s hs => ?_)
    rw [uIcc_of_le hτ.le] at hs
    exact (Real.sinh_pos_iff.mpr (by linarith [hs.1])).ne'
  have hmono : ∫ s in (0 : ℝ)..τ, Real.sqrt s ≤
      ∫ s in (0 : ℝ)..τ, Real.sqrt s * (Real.cosh (1 + s) / Real.sinh (1 + s)) := by
    refine intervalIntegral.integral_mono_on hτ.le
      (Real.continuous_sqrt.intervalIntegrable _ _) (hcont.intervalIntegrable) fun s hs => ?_
    exact le_mul_of_one_le_right (Real.sqrt_nonneg s)
      (one_lt_coth (1 + s) (by linarith [hs.1])).le
  rw [integral_sqrt τ hτ.le] at hmono
  calc τ / 3 = 1 / (2 * Real.sqrt τ) * (2 / 3 * τ * Real.sqrt τ) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)

/-- The equatorial curvature decays exponentially: for `s ≥ 0`,
`1/sinh(1 + s) ≤ e^{-s}`. Equivalently `e^{-s} sinh(1 + s) = (e - e^{-1-2s})/2 ≥ 1`,
which holds because `e^{-1-2s} ≤ e^{-1}` (this is where `s ≥ 0` is used) and
`e - e^{-1} > 2`. -/
theorem one_div_sinh_one_add_le (s : ℝ) (hs : 0 ≤ s) :
    1 / Real.sinh (1 + s) ≤ Real.exp (-s) := by
  have hsh : 0 < Real.sinh (1 + s) := Real.sinh_pos_iff.mpr (by linarith)
  rw [div_le_iff₀ hsh, Real.sinh_eq, Real.exp_add, Real.exp_neg, Real.exp_neg (1 + s),
    Real.exp_add]
  have he := Real.exp_one_gt_d9
  have ha : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hapos : 0 < Real.exp s := Real.exp_pos s
  have hA : 1 ≤ Real.exp s ^ 2 := by nlinarith
  have hE : 1 ≤ Real.exp 1 ^ 2 - 2 * Real.exp 1 := by nlinarith
  field_simp
  nlinarith [mul_le_mul hA hE zero_le_one (by positivity : (0 : ℝ) ≤ Real.exp s ^ 2)]

/-- `∫₁^τ s e^{-s} ds = 2/e - (τ + 1) e^{-τ}`, from the antiderivative `-(s + 1) e^{-s}`. -/
private lemma integral_mul_exp_neg (τ : ℝ) :
    ∫ s in (1 : ℝ)..τ, s * Real.exp (-s) =
      2 * Real.exp (-1) - (τ + 1) * Real.exp (-τ) := by
  have hderiv : ∀ s ∈ uIcc (1 : ℝ) τ,
      HasDerivAt (fun s => -(s + 1) * Real.exp (-s)) (s * Real.exp (-s)) s := by
    intro s _
    have h : HasDerivAt (fun s => -(s + 1) * Real.exp (-s))
        (-1 * Real.exp (-s) + -(s + 1) * (Real.exp (-s) * -1)) s :=
      (((hasDerivAt_id s).add_const 1).neg).mul (hasDerivAt_neg s).exp
    exact h.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- The equatorial tail is bounded independently of `τ`: for `τ ≥ 1`,
`∫₁^τ √s / sinh(1 + s) ds ≤ 2/e`. On `[1, τ]` we use `√s ≤ s` (true because `s ≥ 1`) and
`1/sinh(1 + s) ≤ e^{-s}` (`one_div_sinh_one_add_le`), then `∫₁^τ s e^{-s} ds ≤ 2/e`. -/
theorem equator_tail_le (τ : ℝ) (hτ : 1 ≤ τ) :
    ∫ s in (1 : ℝ)..τ, Real.sqrt s * (1 / Real.sinh (1 + s)) ≤ 2 / Real.exp 1 := by
  have hcont : ContinuousOn (fun s => Real.sqrt s * (1 / Real.sinh (1 + s)))
      (uIcc 1 τ) := by
    refine Real.continuous_sqrt.continuousOn.mul (ContinuousOn.div (by fun_prop)
      (by fun_prop) fun s hs => ?_)
    rw [uIcc_of_le hτ] at hs
    exact (Real.sinh_pos_iff.mpr (by linarith [hs.1])).ne'
  have hmono : ∫ s in (1 : ℝ)..τ, Real.sqrt s * (1 / Real.sinh (1 + s)) ≤
      ∫ s in (1 : ℝ)..τ, s * Real.exp (-s) := by
    refine intervalIntegral.integral_mono_on hτ hcont.intervalIntegrable
      (by apply Continuous.intervalIntegrable; fun_prop) fun s hs => ?_
    have hs1 : 1 ≤ s := hs.1
    refine mul_le_mul (Real.sqrt_le_self_iff.mpr (Or.inr hs1))
      (one_div_sinh_one_add_le s (by linarith)) ?_ (by linarith)
    exact (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by linarith))).le
  rw [integral_mul_exp_neg τ] at hmono
  have h1 : 0 ≤ (τ + 1) * Real.exp (-τ) := by
    have := Real.exp_pos (-τ)
    positivity
  rw [Real.exp_neg, ← div_eq_mul_inv] at hmono
  linarith

/-- Pointwise bound on the meridian speed at `T = 2`:
`√u(x, 2) ≤ √(2 sinh 2) e^{-x/2}` for every `x`. It follows from
`u(x, 2) ≤ sinh 2 / cosh x ≤ 2 sinh 2 e^{-x}`, using `cosh x ≥ e^x/2` and `cosh 2 > 0`. -/
theorem sqrt_u_two_le (x : ℝ) :
    Real.sqrt (u x 2) ≤ Real.sqrt (2 * Real.sinh 2) * Real.exp (-x / 2) := by
  have hs2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  have hc := cosh_add_cosh_pos x 2
  have hc2 := Real.cosh_pos 2
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity), sq,
    ← Real.exp_add, show -x / 2 + -x / 2 = -x by ring, u, div_le_iff₀ hc]
  have hkey : 1 ≤ 2 * Real.exp (-x) * Real.cosh x := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hx := Real.exp_pos x
    field_simp
    nlinarith [Real.exp_pos (-x), sq_nonneg (Real.exp x)]
  have hpos : 0 < Real.exp (-x) * Real.cosh 2 := mul_pos (Real.exp_pos _) hc2
  nlinarith

/-- The half meridian `x ∈ (0, ∞)` (equator to pole) of the time-`T = 2` metric has finite
length at most `D_m = 2√(2 sinh 2)`: `√u(·, 2)` is integrable on `(0, ∞)` and
`∫₀^∞ √u(x, 2) dx ≤ 2√(2 sinh 2)`, from `sqrt_u_two_le` and `∫₀^∞ e^{-x/2} dx = 2`. -/
theorem integral_sqrt_u_two_le :
    IntegrableOn (fun x => Real.sqrt (u x 2)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.sqrt (u x 2) ≤ 2 * Real.sqrt (2 * Real.sinh 2) := by
  have hexp : ∀ x : ℝ, Real.exp (-x / 2) = Real.exp (-(1 / 2) * x) := fun x => by
    ring_nf
  have hg : IntegrableOn (fun x : ℝ => Real.sqrt (2 * Real.sinh 2) * Real.exp (-x / 2))
      (Ioi 0) := by
    simp_rw [hexp]
    exact (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _
  have hf : IntegrableOn (fun x => Real.sqrt (u x 2)) (Ioi 0) := by
    refine hg.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      unfold u
      exact Real.continuous_sqrt.comp (continuous_const.div (by fun_prop)
        fun x => (cosh_add_cosh_pos x 2).ne')
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact sqrt_u_two_le x
  refine ⟨hf, ?_⟩
  calc ∫ x in Ioi (0 : ℝ), Real.sqrt (u x 2)
      ≤ ∫ x in Ioi (0 : ℝ), Real.sqrt (2 * Real.sinh 2) * Real.exp (-x / 2) :=
        setIntegral_mono hf hg fun x => sqrt_u_two_le x
    _ = 2 * Real.sqrt (2 * Real.sinh 2) := by
        simp_rw [hexp]
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
        simp only [mul_zero, Real.exp_zero]
        ring

/-- The trip budget is below `24`:
`(2/3)(coth 1 + D_m²) + 2/e < 24` with `D_m = 2√(2 sinh 2)`. The numerics are
`D_m² = 8 sinh 2 < 32` (`sinh 2 < e²/2 < 4`), `coth 1 < 2` (equivalent to `e² > 3`) and
`2/e < 1`, so the left side is below `(2/3)·34 + 1 < 24`. -/
theorem trip_budget_lt :
    2 / 3 * (Real.cosh 1 / Real.sinh 1 + (2 * Real.sqrt (2 * Real.sinh 2)) ^ 2) +
      2 / Real.exp 1 < 24 := by
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hs2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr two_pos
  have hD : (2 * Real.sqrt (2 * Real.sinh 2)) ^ 2 = 8 * Real.sinh 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsinh2 : Real.sinh 2 < 4 := by
    rw [Real.sinh_eq, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have := Real.exp_pos (-(1 + 1))
    have hee : Real.exp 1 * Real.exp 1 < 8 := by nlinarith
    rw [div_lt_iff₀ (by norm_num)]
    linarith
  have hcoth : Real.cosh 1 / Real.sinh 1 < 2 := by
    rw [div_lt_iff₀ hs1, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp
    nlinarith
  have hinv : 2 / Real.exp 1 < 1 := by
    rw [div_lt_one hepos]
    linarith
  rw [hD]
  linarith

/-- The equator path is cheap: if `1 ≤ τ` and the first-unit cost `C₀` is at most
`(2/3)(coth 1 + D_m²)` with `D_m = 2√(2 sinh 2)` (the page's bound for travelling from the
pole to the equator during `s ∈ [0, 1]`, *not proved here* and taken as a hypothesis), then
the normalized cost `(1/(2√τ))(C₀ + ∫₁^τ √s / sinh(1 + s) ds)` is `< 12/√τ`. Uses
`equator_tail_le` (where `1 ≤ τ` enters) and `trip_budget_lt`. -/
theorem equator_cost_lt (τ C₀ : ℝ) (hτ : 1 ≤ τ)
    (hC₀ : C₀ ≤ 2 / 3 * (Real.cosh 1 / Real.sinh 1 + (2 * Real.sqrt (2 * Real.sinh 2)) ^ 2)) :
    1 / (2 * Real.sqrt τ) *
        (C₀ + ∫ s in (1 : ℝ)..τ, Real.sqrt s * (1 / Real.sinh (1 + s))) <
      12 / Real.sqrt τ := by
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (by linarith)
  have hsum : C₀ + ∫ s in (1 : ℝ)..τ, Real.sqrt s * (1 / Real.sinh (1 + s)) < 24 := by
    linarith [equator_tail_le τ hτ, trip_budget_lt]
  calc 1 / (2 * Real.sqrt τ) *
        (C₀ + ∫ s in (1 : ℝ)..τ, Real.sqrt s * (1 / Real.sinh (1 + s)))
      < 1 / (2 * Real.sqrt τ) * 24 := mul_lt_mul_of_pos_left hsum (by positivity)
    _ = 12 / Real.sqrt τ := by
        field_simp
        norm_num

/-- At `τ = 144` (so `2√τ = 24`) the two paths separate cleanly: under the first-unit
hypothesis of `equator_cost_lt`, the normalized equatorial cost is `< 1`, while staying at
the pole costs at least `144/3 = 48` (`stay_cost_ge`). -/
theorem cost_comparison_144 (C₀ : ℝ)
    (hC₀ : C₀ ≤ 2 / 3 * (Real.cosh 1 / Real.sinh 1 + (2 * Real.sqrt (2 * Real.sinh 2)) ^ 2)) :
    1 / (2 * Real.sqrt 144) *
          (C₀ + ∫ s in (1 : ℝ)..144, Real.sqrt s * (1 / Real.sinh (1 + s))) < 1 ∧
      48 ≤
        1 / (2 * Real.sqrt 144) *
          ∫ s in (0 : ℝ)..144, Real.sqrt s * (Real.cosh (1 + s) / Real.sinh (1 + s)) := by
  have h12 : Real.sqrt 144 = 12 := by
    rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h := equator_cost_lt 144 C₀ (by norm_num) hC₀
    rw [h12] at h ⊢
    norm_num at h ⊢
    exact h
  · have h := stay_cost_ge 144 (by norm_num)
    rw [h12] at h ⊢
    linarith

end RicciFlow.Analysis.RosenauPathCost
