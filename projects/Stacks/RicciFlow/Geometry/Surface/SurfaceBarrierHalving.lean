/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Scalar steps behind smooth convergence of surfaces in genus at least one

Source: the lesson "Smooth convergence in genus at least one",
`/riemannian-geometry/ricci-flow/surfaces/other.html`. The page proves that the normalized
Ricci flow on a closed surface with `χ ≤ 0` converges smoothly. Its geometric arguments
(maximum principles, Bochner formulas, geodesics) are written proofs and are *not* proved
here. This file checks the explicit one-variable calculations those arguments end with.

* **Every frequency at once** (fold `#wave`). For `n ≥ 1` and the heat solution
  `e^{-n²τ} sin(nx)/n`, the squared maximum slope at time `τ` is `e^{-2n²τ}` and the squared
  initial height is `1/n²`; their ratio is `n² e^{-2n²τ}`. Multiplied by the time `τ` it is
  `τ n² e^{-2n²τ}`, and writing `y = 2n²τ` this equals `½ y e^{-y}`, so it is at most `1/(2e)`
  (`frequency_bound`; the scalar inequality holds for every real `τ` and every natural `n`).
  Without the weight `τ` there is no such bound: at `n = 1`, `τ = 0` the ratio is `1`. For
  `n ≠ 0` the bound is attained at `τ = 1/(2n²)` (`frequency_bound_attained`), so no smaller
  frequency-free constant works.
* **The logistic lower barrier** (section `#barriers`, fold `#compare`). Units with `r = -1`.
  For `d > 1` put `s(t) = -1 / (1 - (1 - 1/d) e^{-t})` (`lowerBarrier`). Then `s(0) = -d`,
  and for `t ≥ 0`: `s' = s (s + 1)`, `s < -1`, `s` is strictly increasing on `[0, ∞)` and
  tends to `-1`, and `-1 - s(t) ≤ (d - 1) e^{-t}`, strictly for `t > 0`. So `s` is a better
  lower barrier for `R` than `-1 - (d - 1) e^{-t}`. The comparison `R ≥ s` itself (a minimum
  principle) is not proved here.
* **The upper barrier** (section `#barriers`). For `C > 0`, `-1 + C e^{-t} < 0` exactly when
  `t > log C` (`upperBarrier_neg_iff`); with `C = 3` this is the page's `t > log 3`.
* **One halving step** (section `#half`, box `#halving`). If the maximum principle gives
  `2τ G² ≤ ω²/4` for the slope bound `G = ‖∇f(s + τ)‖_∞` and the geodesic estimate gives
  `ω' ≤ D G` for the new oscillation `ω' = ω(s + τ)`, then `ω' ≤ D/√(8τ) · ω`
  (`halving_step`); at `τ = D²/2` this is `ω' ≤ ω/2` (`halving_at_half_diameter_sq`).
* **The semicircle time** (fold `#semicircle`). At `τ = 9D²/(2π²)` the angle
  `α = min{π, D/√(2τ)}` equals `π/3` (`semicircle_angle`), so `sin(α/2) = 1/2`
  (`semicircle_sin_half`), and this time is shorter than `D²/2` (`semicircle_time_lt`).
* **One unit of smoothing** (section `#torus-curvature`, box `#torus-step`). For `ω ≥ 0`,
  `e^{-2K} R² ≤ ω²/4` gives `|R| ≤ ½ e^K ω` (`torus_step`).

Passing from repeated halving `ω(s + T) ≤ ω(s)/2` to the exponential bound
`ω(t) ≤ 2 e^{-λt} ω(0)`, `λ = log 2 / T` (fold `#iterate`), is the site's
`RicciFlow.Geometry.KahlerHeat.halving_decay`. Besides the one-step inequalities it uses
`T > 0`, `ω(0) ≥ 0` and that the oscillation is nonincreasing for `t ≥ 0`, which gives
`ω(t) ≤ ω(nT)` for `nT ≤ t < (n + 1)T`; without monotonicity it fails, for example for
`T = 1` and `ω(t) = max(0, t(1 - t))` at `t = 1/2`. That theorem
(`/foundations/kahler-ricci-flow/lean/kahler-heat.html#halving`) is in the site's own Lean
file `KahlerHeat.lean`, not in this repository; it is not reproved here.
-/

namespace RicciFlow.Geometry.Surface.SurfaceBarrierHalving

open Filter

/-! ### Every frequency at once -/

/-- **One estimate for every frequency** (fold `#wave`). For the heat solution
`e^{-n²τ} sin(nx)/n` on a circle with `n ≥ 1`, the squared maximum slope at time `τ` is
`e^{-2n²τ}` and the squared initial height is `1/n²`; their ratio is `n² e^{-2n²τ}`, and
multiplied by `τ` it is `τ n² e^{-2n²τ}`. With `y = 2n²τ` this is `½ y e^{-y}`, and
`y e^{-y} ≤ e^{-1}` for every real `y`, so the weighted ratio is at most `1/(2e)`. The scalar
inequality holds for every real `τ` and every natural `n`; the wave reading needs `n ≠ 0`. -/
theorem frequency_bound (τ : ℝ) (n : ℕ) :
    τ * (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) ^ 2 * τ) ≤ 1 / (2 * Real.exp 1) := by
  have h := Real.mul_exp_neg_le_exp_neg_one (2 * (n : ℝ) ^ 2 * τ)
  rw [show -2 * (n : ℝ) ^ 2 * τ = -(2 * (n : ℝ) ^ 2 * τ) by ring]
  calc τ * (n : ℝ) ^ 2 * Real.exp (-(2 * (n : ℝ) ^ 2 * τ))
      = (2 * (n : ℝ) ^ 2 * τ) * Real.exp (-(2 * (n : ℝ) ^ 2 * τ)) / 2 := by ring
    _ ≤ Real.exp (-1) / 2 := by linarith
    _ = 1 / (2 * Real.exp 1) := by rw [Real.exp_neg]; ring

/-- **The frequency bound is sharp** (fold `#wave`). For a frequency `n ≥ 1`, at the time
`τ = 1/(2n²)` (that is, `y = 2n²τ = 1`) the ratio `τ n² e^{-2n²τ}` equals `1/(2e)`. So no
frequency-independent constant smaller than `1/(2e)` works. -/
theorem frequency_bound_attained (n : ℕ) (hn : n ≠ 0) :
    1 / (2 * (n : ℝ) ^ 2) * (n : ℝ) ^ 2 * Real.exp (-2 * (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ) ^ 2)))
      = 1 / (2 * Real.exp 1) := by
  have hm : (n : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn)
  have h1 : -2 * (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ) ^ 2)) = -1 := by field_simp
  rw [h1, Real.exp_neg]
  field_simp

/-! ### The logistic lower barrier -/

/-- **The logistic lower barrier** (section `#barriers`). In units with average curvature
`r = -1`, for an initial lower bound `R(0) ≥ -d` with `d > 1`, the page compares the scalar
curvature with
`s(t) = -1 / (1 - (1 - 1/d) e^{-t})`,
the spatially constant solution of `s' = s (s + 1)`, `s(0) = -d` (fold `#compare`). The
denominator is at least `1/d > 0` for `t ≥ 0` (`lowerBarrier_denom_ge`). -/
noncomputable def lowerBarrier (d t : ℝ) : ℝ := -1 / (1 - (1 - 1 / d) * Real.exp (-t))

/-- The denominator `1 - (1 - 1/d) e^{-t}` of the lower barrier is at least `1/d` for
`d > 1` and `t ≥ 0`: the subtracted term is at most `1 - 1/d` because `e^{-t} ≤ 1`. -/
theorem lowerBarrier_denom_ge {d t : ℝ} (hd : 1 < d) (ht : 0 ≤ t) :
    1 / d ≤ 1 - (1 - 1 / d) * Real.exp (-t) := by
  have hd0 : 0 < d := by linarith
  have ha : 0 ≤ 1 - 1 / d := by
    have : 1 / d < 1 := (div_lt_one hd0).mpr hd
    linarith
  have he : Real.exp (-t) ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have := mul_le_of_le_one_right ha he
  linarith

/-- For `d > 1` and `t > 0` the denominator `1 - (1 - 1/d) e^{-t}` is strictly larger than
`1/d`, because `1 - 1/d > 0` and `e^{-t} < 1`. -/
theorem lowerBarrier_denom_gt {d t : ℝ} (hd : 1 < d) (ht : 0 < t) :
    1 / d < 1 - (1 - 1 / d) * Real.exp (-t) := by
  have hd0 : 0 < d := by linarith
  have ha : 0 < 1 - 1 / d := by
    have : 1 / d < 1 := (div_lt_one hd0).mpr hd
    linarith
  have he : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have := mul_lt_of_lt_one_right ha he
  linarith

/-- The lower barrier starts at the initial lower bound: `s(0) = -d`. (No hypothesis on `d`
is needed; for `d = 0` both sides are `0` by Lean's convention `1/0 = 0`.) -/
theorem lowerBarrier_zero (d : ℝ) : lowerBarrier d 0 = -d := by
  unfold lowerBarrier
  rw [neg_zero, Real.exp_zero, mul_one, sub_sub_cancel, one_div, div_inv_eq_mul]
  ring

/-- The algebra behind `s' = s (s + 1)`: if `q = 1 - a e ≠ 0` and `s = -1/q`, then
`s (s + 1) = (1 - q)/q² = a e / q²`, which is the derivative of `-1/q` when `q' = a e`. -/
theorem logistic_algebra {q a e : ℝ} (hq : q ≠ 0) (h : q = 1 - a * e) :
    -1 / q * (-1 / q + 1) = -(-(a * e) / q ^ 2) := by
  have h' : a * e = 1 - q := by linarith
  rw [h']
  field_simp
  ring

/-- **The lower barrier solves the reaction equation** (fold `#compare`). For `d > 1` and
`t ≥ 0`, `s'(t) = s(t) (s(t) + 1)`. The derivative of the denominator
`q = 1 - (1 - 1/d) e^{-t}` is `(1 - 1/d) e^{-t}`, and `q ≥ 1/d > 0` makes `-1/q`
differentiable. -/
theorem hasDerivAt_lowerBarrier {d t : ℝ} (hd : 1 < d) (ht : 0 ≤ t) :
    HasDerivAt (lowerBarrier d) (lowerBarrier d t * (lowerBarrier d t + 1)) t := by
  have hd0 : 0 < d := by linarith
  have hq : 0 < 1 - (1 - 1 / d) * Real.exp (-t) :=
    lt_of_lt_of_le (by positivity) (lowerBarrier_denom_ge hd ht)
  have h1 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h2 : HasDerivAt (fun x => 1 - (1 - 1 / d) * Real.exp (-x))
      ((1 - 1 / d) * Real.exp (-t)) t :=
    ((h1.const_mul (1 - 1 / d)).const_sub 1).congr_deriv (by ring)
  have h4 := (h2.inv hq.ne').neg
  have hfun : (fun x => -(1 - (1 - 1 / d) * Real.exp (-x))⁻¹) = lowerBarrier d := by
    funext x; unfold lowerBarrier; ring
  have h5 : HasDerivAt (lowerBarrier d)
      (-(-((1 - 1 / d) * Real.exp (-t)) / (1 - (1 - 1 / d) * Real.exp (-t)) ^ 2)) t := by
    rw [← hfun]; exact h4
  exact h5.congr_deriv (by unfold lowerBarrier; exact (logistic_algebra hq.ne' rfl).symm)

/-- **The lower barrier lies below the limiting curvature** (section `#barriers`): for
`d > 1` and `t ≥ 0`, `s(t) < -1`, because its denominator lies in `[1/d, 1)`. -/
theorem lowerBarrier_lt_neg_one {d t : ℝ} (hd : 1 < d) (ht : 0 ≤ t) :
    lowerBarrier d t < -1 := by
  have hd0 : 0 < d := by linarith
  have hq : 0 < 1 - (1 - 1 / d) * Real.exp (-t) :=
    lt_of_lt_of_le (by positivity) (lowerBarrier_denom_ge hd ht)
  have ha : 0 < 1 - 1 / d := by
    have : 1 / d < 1 := (div_lt_one hd0).mpr hd
    linarith
  have hae := mul_pos ha (Real.exp_pos (-t))
  unfold lowerBarrier
  rw [div_lt_iff₀ hq]
  linarith

/-- **Comparison with the exponential lower bound** (fold `#compare`). For `d > 1` and
`t ≥ 0`,
`-1 - s(t) = (1 - 1/d) e^{-t} / q(t) ≤ (d - 1) e^{-t}`,
because the denominator `q(t) = 1 - (1 - 1/d) e^{-t}` is at least `1/d`. Equivalently
`s(t) ≥ -1 - (d - 1) e^{-t}`: the logistic barrier is at least as good as the barrier from
the linear comparison. -/
theorem neg_one_sub_lowerBarrier_le {d t : ℝ} (hd : 1 < d) (ht : 0 ≤ t) :
    -1 - lowerBarrier d t ≤ (d - 1) * Real.exp (-t) := by
  have hd0 : 0 < d := by linarith
  have hqd := lowerBarrier_denom_ge hd ht
  have ha : 0 ≤ 1 - 1 / d := by
    have : 1 / d < 1 := (div_lt_one hd0).mpr hd
    linarith
  unfold lowerBarrier
  set q := 1 - (1 - 1 / d) * Real.exp (-t) with hqdef
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hqd
  have h1q : 1 - q = (1 - 1 / d) * Real.exp (-t) := by rw [hqdef]; ring
  have hinv : 1 / q ≤ d := by
    rw [div_le_iff₀ hq]
    have := (div_le_iff₀ hd0).mp hqd
    linarith
  calc -1 - -1 / q = 1 / q * (1 - q) := by
        rw [mul_sub, mul_one, one_div_mul_cancel hq.ne']; ring
    _ = 1 / q * ((1 - 1 / d) * Real.exp (-t)) := by rw [h1q]
    _ ≤ d * ((1 - 1 / d) * Real.exp (-t)) :=
        mul_le_mul_of_nonneg_right hinv (mul_nonneg ha (Real.exp_pos (-t)).le)
    _ = (d - 1) * Real.exp (-t) := by
        rw [← mul_assoc, mul_sub, mul_one, mul_one_div_cancel hd0.ne']

/-- **The logistic barrier is strictly sharper for positive time** (fold `#compare`): for
`d > 1` and `t > 0`, `-1 - s(t) < (d - 1) e^{-t}`, since then the denominator is strictly
larger than `1/d`. -/
theorem neg_one_sub_lowerBarrier_lt {d t : ℝ} (hd : 1 < d) (ht : 0 < t) :
    -1 - lowerBarrier d t < (d - 1) * Real.exp (-t) := by
  have hd0 : 0 < d := by linarith
  have hqd := lowerBarrier_denom_gt hd ht
  have ha : 0 < 1 - 1 / d := by
    have : 1 / d < 1 := (div_lt_one hd0).mpr hd
    linarith
  unfold lowerBarrier
  set q := 1 - (1 - 1 / d) * Real.exp (-t) with hqdef
  have hq : 0 < q := lt_trans (by positivity) hqd
  have h1q : 1 - q = (1 - 1 / d) * Real.exp (-t) := by rw [hqdef]; ring
  have hinv : 1 / q < d := by
    rw [div_lt_iff₀ hq]
    have := (div_lt_iff₀ hd0).mp hqd
    linarith
  calc -1 - -1 / q = 1 / q * (1 - q) := by
        rw [mul_sub, mul_one, one_div_mul_cancel hq.ne']; ring
    _ = 1 / q * ((1 - 1 / d) * Real.exp (-t)) := by rw [h1q]
    _ < d * ((1 - 1 / d) * Real.exp (-t)) :=
        mul_lt_mul_of_pos_right hinv (mul_pos ha (Real.exp_pos (-t)))
    _ = (d - 1) * Real.exp (-t) := by
        rw [← mul_assoc, mul_sub, mul_one, mul_one_div_cancel hd0.ne']

/-- **The lower barrier increases** (section `#barriers`): for `d > 1`, `s` is strictly
increasing on `[0, ∞)`, because its positive denominator `1 - (1 - 1/d) e^{-t}` increases. -/
theorem lowerBarrier_strictMonoOn {d : ℝ} (hd : 1 < d) :
    StrictMonoOn (lowerBarrier d) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hd0 : 0 < d := by linarith
  have ha : 0 < 1 - 1 / d := by
    have : 1 / d < 1 := (div_lt_one hd0).mpr hd
    linarith
  have hqx : 0 < 1 - (1 - 1 / d) * Real.exp (-x) :=
    lt_of_lt_of_le (by positivity) (lowerBarrier_denom_ge hd hx)
  have he : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
  have hlt : 1 - (1 - 1 / d) * Real.exp (-x) < 1 - (1 - 1 / d) * Real.exp (-y) := by
    have := mul_lt_mul_of_pos_left he ha
    linarith
  unfold lowerBarrier
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact one_div_lt_one_div_of_lt hqx hlt

/-- **The lower barrier tends to the limiting curvature** (section `#barriers`):
`s(t) → -1` as `t → ∞`, because `e^{-t} → 0`. (True for every real `d`.) -/
theorem tendsto_lowerBarrier (d : ℝ) :
    Tendsto (lowerBarrier d) atTop (nhds (-1)) := by
  have h : Tendsto (fun t => 1 - (1 - 1 / d) * Real.exp (-t)) atTop
      (nhds (1 - (1 - 1 / d) * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
  have h2 := (tendsto_const_nhds (x := (-1 : ℝ))).div h (by norm_num)
  rw [show (-1 : ℝ) / (1 - (1 - 1 / d) * 0) = -1 by norm_num] at h2
  exact h2.congr (fun t => rfl)

/-! ### The upper barrier -/

/-- **When the upper barrier turns negative** (section `#barriers`). For `C > 0`,
`-1 + C e^{-t} < 0` exactly when `t > log C`. With `C = 3` this is the page's statement that
`R < 0` everywhere for `t > log 3` (given `R ≤ -1 + C e^{-t}`, not proved here). -/
theorem upperBarrier_neg_iff {C : ℝ} (hC : 0 < C) (t : ℝ) :
    -1 + C * Real.exp (-t) < 0 ↔ Real.log C < t := by
  rw [Real.log_lt_iff_lt_exp hC, ← div_lt_one (Real.exp_pos t), div_eq_mul_inv,
    ← Real.exp_neg]
  constructor <;> intro h <;> linarith

/-! ### Halving the oscillation on the torus -/

/-- **One halving step** (section `#half`, box `#halving`). Let `D ≥ 0` be the diameter bound,
`τ > 0` the waiting time, `ω ≥ 0` the oscillation at the start, `G` a slope bound at time
`s + τ` and `ω'` the oscillation then. The maximum principle gives `2τ G² ≤ ω²/4` and the
geodesic estimate gives `ω' ≤ D G`. Then `ω' ≤ D/√(8τ) · ω`: from the first hypothesis
`|G| √(8τ) ≤ ω`. (The sign of `G` is not needed.) -/
theorem halving_step {D τ ω ω' G : ℝ} (hD : 0 ≤ D) (hτ : 0 < τ) (hω : 0 ≤ ω)
    (h1 : 2 * τ * G ^ 2 ≤ ω ^ 2 / 4) (h2 : ω' ≤ D * G) :
    ω' ≤ D / Real.sqrt (8 * τ) * ω := by
  have hr : 0 < Real.sqrt (8 * τ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : (|G| * Real.sqrt (8 * τ)) ^ 2 ≤ ω ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by linarith)]
    nlinarith
  have hGr : |G| * Real.sqrt (8 * τ) ≤ ω :=
    calc |G| * Real.sqrt (8 * τ) = Real.sqrt ((|G| * Real.sqrt (8 * τ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (ω ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ω := Real.sqrt_sq hω
  calc ω' ≤ D * G := h2
    _ ≤ D * |G| := mul_le_mul_of_nonneg_left (le_abs_self G) hD
    _ ≤ D / Real.sqrt (8 * τ) * ω := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      calc D * |G| * Real.sqrt (8 * τ) = D * (|G| * Real.sqrt (8 * τ)) := by ring
        _ ≤ D * ω := mul_le_mul_of_nonneg_left hGr hD

/-- **Halving at time `D²/2`** (box `#halving`). With the waiting time `τ = D²/2` for a
diameter bound `D > 0`, the factor `D/√(8τ)` equals `1/2`, so the two hypotheses of
`halving_step` give `ω' ≤ ω/2`. -/
theorem halving_at_half_diameter_sq {D ω ω' G : ℝ} (hD : 0 < D) (hω : 0 ≤ ω)
    (h1 : 2 * (D ^ 2 / 2) * G ^ 2 ≤ ω ^ 2 / 4) (h2 : ω' ≤ D * G) : ω' ≤ ω / 2 := by
  have hτ : 0 < D ^ 2 / 2 := by have := pow_pos hD 2; linarith
  have hs : Real.sqrt (8 * (D ^ 2 / 2)) = 2 * D := by
    rw [show 8 * (D ^ 2 / 2) = (2 * D) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have h := halving_step hD.le hτ hω h1 h2
  rw [hs] at h
  calc ω' ≤ D / (2 * D) * ω := h
    _ = ω / 2 := by field_simp

/-- **The semicircle angle** (fold `#semicircle`). For a diameter bound `D > 0` and the
waiting time `τ = 9D²/(2π²)`, the angle `α = min{π, D/√(2τ)}` equals `π/3`, because
`√(2τ) = 3D/π`. -/
theorem semicircle_angle {D : ℝ} (hD : 0 < D) :
    min Real.pi (D / Real.sqrt (2 * (9 * D ^ 2 / (2 * Real.pi ^ 2)))) = Real.pi / 3 := by
  have hpi := Real.pi_pos
  have hs : Real.sqrt (2 * (9 * D ^ 2 / (2 * Real.pi ^ 2))) = 3 * D / Real.pi := by
    rw [show 2 * (9 * D ^ 2 / (2 * Real.pi ^ 2)) = (3 * D / Real.pi) ^ 2 by ring]
    exact Real.sqrt_sq (div_nonneg (by linarith) hpi.le)
  rw [hs, show D / (3 * D / Real.pi) = Real.pi / 3 by field_simp]
  exact min_eq_right (by linarith)

/-- **The semicircle time halves the oscillation** (fold `#semicircle`). At
`τ = 9D²/(2π²)`, `sin(α/2) = sin(π/6) = 1/2`, so the bound `ω(s + τ) ≤ ω(s) sin(α/2)`
(proved on the page, not here) halves the oscillation. -/
theorem semicircle_sin_half {D : ℝ} (hD : 0 < D) :
    Real.sin (min Real.pi (D / Real.sqrt (2 * (9 * D ^ 2 / (2 * Real.pi ^ 2)))) / 2)
      = 1 / 2 := by
  rw [semicircle_angle hD, show Real.pi / 3 / 2 = Real.pi / 6 by ring]
  exact Real.sin_pi_div_six

/-- **The semicircle time is shorter** (fold `#semicircle`): `9D²/(2π²) < D²/2` for `D > 0`,
because `π > 3`. Numerically `9/(2π²) ≈ 0.456`. -/
theorem semicircle_time_lt {D : ℝ} (hD : 0 < D) :
    9 * D ^ 2 / (2 * Real.pi ^ 2) < D ^ 2 / 2 := by
  have hpi := Real.pi_gt_three
  have hD2 := pow_pos hD 2
  have hπ : 9 < Real.pi ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_lt_mul_of_pos_left hπ hD2]

/-! ### One unit of smoothing on the torus -/

/-- **One unit of smoothing** (section `#torus-curvature`, box `#torus-step`). If the
maximum principle gives `e^{-2K} R² ≤ ω²/4` for a curvature value `R` at time `s + 1` and
the oscillation `ω ≥ 0` at time `s`, then `|R| ≤ ½ e^K ω`. Multiply by `e^{2K} = (e^K)²` and
take square roots. (No sign condition on `K` is needed.) -/
theorem torus_step {K R ω : ℝ} (hω : 0 ≤ ω) (h : Real.exp (-2 * K) * R ^ 2 ≤ ω ^ 2 / 4) :
    |R| ≤ Real.exp K * ω / 2 := by
  have hE : Real.exp K ^ 2 * Real.exp (-2 * K) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show K + K + -2 * K = 0 by ring, Real.exp_zero]
  have hsq : R ^ 2 ≤ (Real.exp K * ω / 2) ^ 2 :=
    calc R ^ 2 = (Real.exp K ^ 2 * Real.exp (-2 * K)) * R ^ 2 := by rw [hE, one_mul]
      _ = Real.exp K ^ 2 * (Real.exp (-2 * K) * R ^ 2) := by ring
      _ ≤ Real.exp K ^ 2 * (ω ^ 2 / 4) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (Real.exp K * ω / 2) ^ 2 := by ring
  calc |R| = Real.sqrt (R ^ 2) := (Real.sqrt_sq_eq_abs R).symm
    _ ≤ Real.sqrt ((Real.exp K * ω / 2) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.exp K * ω / 2 :=
        Real.sqrt_sq (div_nonneg (mul_nonneg (Real.exp_pos K).le hω) (by norm_num))

end RicciFlow.Geometry.Surface.SurfaceBarrierHalving
