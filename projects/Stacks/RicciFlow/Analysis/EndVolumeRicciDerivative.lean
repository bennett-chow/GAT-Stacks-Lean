/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Derivative of the end slope in the strict Ricci bound

Page: `geometric-analysis/harmonic-functions/end-volume.html`, the fold-out `#strict`
("How do we keep the full Ricci tensor strictly above the bound?").

On that page the end of the model is parametrized by `t ∈ ℝ`, and `s = tanh t ∈ (-1, 1)`.
For a fixed torus point, `w(s) > 0` is the slice profile, `δ = 1 - s²`, `u = w_s / w`
and the warping slope is `b = f_t / f = s + δ u`. The page uses
`ds/dt = δ`, `δ' = -2 s δ` and the Riccati form `f_tt / f = b_t + b²` to compute
`b_t + b² = 1 - D δ²` with `D = - w_ss / w`.

This file proves the one-variable derivative statements behind that calculation.

* `hasDerivAt_tanh`: `d/dt tanh t = 1 - tanh² t`.
* `hasDerivAt_ratio_riccati`: if `f' = g` at `t`, `g' = g₂` at `t` and `f t ≠ 0`, then
  `(g / f)' = g₂ / f - (g / f)²` at `t`. With `g = f_t` and `b = f_t / f` this is
  `b_t = f_tt / f - b²`, the Riccati form used on the page.
* `hasDerivAt_endSlope_expanded`: for `b(r) = tanh r + (1 - tanh² r) · w'(tanh r) / w(tanh r)`,
  `b_t = δ - 2 s δ u + δ² u_s` with `u_s = w₂ / w - u²`, where `w₂` is the derivative of `w'`
  at `s`. This needs only `w` differentiable at `s` with derivative `w'(s)`, `w'`
  differentiable at `s`, and `w(s) ≠ 0`.
* `hasDerivAt_endSlope`: under the same hypotheses, `b_t = 1 + δ² w₂ / w - b²`, i.e.
  `b_t + b² = 1 + δ² w₂ / w`. The two terms linear in `u` cancel. Here `w₂` is the
  derivative of the function `w'` at `s`. If `w'` equals `deriv w` near `s`, then
  `w₂ = w_ss(s)` and the right side is `1 - D δ²` with `D = - w_ss / w`. Agreement of `w'` with
  the derivative of `w` at the single point `s` does not justify this substitution: for
  `t = 0`, `w ≡ 1` and `w'(x) = x` every hypothesis holds with `w₂ = 1`, and `b_t(0) = 2`,
  whereas `w_ss(0) = 0` would give `1`.
* `hasDerivAt_coshWronskian` and `coshWronskian_antitone`: for `C(r) = cosh(a r)`,
  `(C y' - C' y)' = C (y'' - a² y)`; hence `y'' ≤ a² y` everywhere makes `C y' - C' y`
  nonincreasing.

Not proved here: the lower bound `D ≥ α ε²`, the inequality `1 - b² ≥ δ/2`, the Ricci block
calculation, the scaling estimates and the positivity of `Ric + m g`.

The polynomial identity `b_t + b² = 1 - D δ²`, with `b_t` treated as a symbol, is the algebraic
companion in the related development (`RicciFlow/Analysis/EndVolumeCoshModel.lean`, not imported here).
Codex's independent review of #601 proposed stating the actual derivative and checked the
chain-rule computation and the `cosh` comparison in its own Lean tests; this file states them.
-/

namespace RicciFlow.Analysis.EndVolumeRicciDerivative

/-- The derivative of the hyperbolic tangent: `d/dt tanh t = 1 - tanh² t`.
Proved from `tanh = sinh / cosh`, `cosh > 0` and `cosh² - sinh² = 1`. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hc
  have he : Real.sinh / Real.cosh = Real.tanh := by
    funext x; exact (Real.tanh_eq_sinh_div_cosh x).symm
  rw [he] at h
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- Riccati form of a logarithmic derivative. Let `f` have derivative `g t` at `t`, let `g`
have derivative `g₂` at `t`, and assume `f t ≠ 0` (used for the quotient rule). Then the
slope `b = g / f` satisfies `b'(t) = g₂ / f t - b(t)²`. With `g = f_t`, this is
`f_tt / f = b_t + b²`. -/
theorem hasDerivAt_ratio_riccati {f g : ℝ → ℝ} {g2 t : ℝ} (hf : HasDerivAt f (g t) t)
    (hg : HasDerivAt g g2 t) (hft : f t ≠ 0) :
    HasDerivAt (fun r => g r / f r) (g2 / f t - (g t / f t) ^ 2) t := by
  convert hg.div hf hft using 1
  field_simp

/-- Expanded derivative of the end slope `b(r) = s + δ u` with `s = tanh r`, `δ = 1 - s²`,
`u = w'(s) / w(s)`. Assume `w` has derivative `w'(s)` at `s = tanh t`, `w'` has derivative
`w₂` at `s`, and `w(s) ≠ 0` (for the quotient rule). Then, with `u_s = w₂ / w(s) - u²`,
`b_t = δ - 2 s δ u + δ² u_s`. This uses `ds/dt = δ` and `dδ/dt = -2 s δ`. -/
theorem hasDerivAt_endSlope_expanded {w w' : ℝ → ℝ} {w2 t : ℝ}
    (hw : HasDerivAt w (w' (Real.tanh t)) (Real.tanh t))
    (hw' : HasDerivAt w' w2 (Real.tanh t)) (hws : w (Real.tanh t) ≠ 0) :
    HasDerivAt
      (fun r => Real.tanh r + (1 - Real.tanh r ^ 2) * (w' (Real.tanh r) / w (Real.tanh r)))
      ((1 - Real.tanh t ^ 2)
        - 2 * Real.tanh t * (1 - Real.tanh t ^ 2) * (w' (Real.tanh t) / w (Real.tanh t))
        + (1 - Real.tanh t ^ 2) ^ 2
          * (w2 / w (Real.tanh t) - (w' (Real.tanh t) / w (Real.tanh t)) ^ 2)) t := by
  have hs := hasDerivAt_tanh t
  have hu : HasDerivAt (fun x => w' x / w x)
      (w2 / w (Real.tanh t) - (w' (Real.tanh t) / w (Real.tanh t)) ^ 2) (Real.tanh t) :=
    hasDerivAt_ratio_riccati hw hw' hws
  have hus := hu.comp t hs
  have hδ := ((hs.pow 2).const_sub 1)
  have h := hs.add (hδ.mul hus)
  convert h using 1
  · funext r
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  · simp only [Pi.pow_apply, Function.comp_apply]
    ring

/-- Riccati form of the end slope. Under the hypotheses of `hasDerivAt_endSlope_expanded`,
`b_t = 1 + δ² w₂ / w(s) - b²`, i.e. `b_t + b² = 1 + δ² w₂ / w(s)`. The terms `∓ 2 s δ u`
cancel and `s² + δ = 1`. When `w' = deriv w` on a neighbourhood of `s` (as in the smooth
geometric application), `w₂ = w_ss(s)` and this reads `b_t + b² = 1 - D δ²` with
`D = - w_ss / w`; the pointwise hypotheses alone do not identify `w₂` with `w_ss(s)`. -/
theorem hasDerivAt_endSlope {w w' : ℝ → ℝ} {w2 t : ℝ}
    (hw : HasDerivAt w (w' (Real.tanh t)) (Real.tanh t))
    (hw' : HasDerivAt w' w2 (Real.tanh t)) (hws : w (Real.tanh t) ≠ 0) :
    HasDerivAt
      (fun r => Real.tanh r + (1 - Real.tanh r ^ 2) * (w' (Real.tanh r) / w (Real.tanh r)))
      (1 + (1 - Real.tanh t ^ 2) ^ 2 * (w2 / w (Real.tanh t))
        - (Real.tanh t + (1 - Real.tanh t ^ 2) * (w' (Real.tanh t) / w (Real.tanh t))) ^ 2)
      t := by
  convert hasDerivAt_endSlope_expanded hw hw' hws using 1
  ring

/-- Derivative of the `cosh` Wronskian. For `C(r) = cosh(a r)`, so `C' = a sinh(a r)`, and `y`
with derivatives `y'`, `y''` at `t`, the quantity `C y' - C' y` has derivative
`C (y'' - a² y)` at `t`. -/
theorem hasDerivAt_coshWronskian {a t : ℝ} {y y' y'' : ℝ → ℝ} (hy : HasDerivAt y (y' t) t)
    (hy' : HasDerivAt y' (y'' t) t) :
    HasDerivAt (fun r => Real.cosh (a * r) * y' r - a * Real.sinh (a * r) * y r)
      (Real.cosh (a * t) * (y'' t - a ^ 2 * y t)) t := by
  have hl : HasDerivAt (fun r => a * r) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  have hc := (Real.hasDerivAt_cosh (a * t)).comp t hl
  have hs := (Real.hasDerivAt_sinh (a * t)).comp t hl
  have h := (hc.mul hy').sub ((hs.const_mul a).mul hy)
  convert h using 1
  · funext r
    simp only [Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  · simp only [Function.comp_apply]
    ring

/-- Comparison with `cosh`. If `y` is twice differentiable everywhere with
`y'' ≤ a² y`, then `C y' - C' y` with `C(r) = cosh(a r)` is nonincreasing: its derivative
`cosh(a r) (y'' - a² y)` is `≤ 0` because `cosh > 0`. -/
theorem coshWronskian_antitone {a : ℝ} {y y' y'' : ℝ → ℝ} (hy : ∀ r, HasDerivAt y (y' r) r)
    (hy' : ∀ r, HasDerivAt y' (y'' r) r) (hle : ∀ r, y'' r ≤ a ^ 2 * y r) :
    Antitone (fun r => Real.cosh (a * r) * y' r - a * Real.sinh (a * r) * y r) := by
  have hd := fun r => hasDerivAt_coshWronskian (a := a) (hy r) (hy' r)
  refine antitone_of_deriv_nonpos (fun r => (hd r).differentiableAt) fun r => ?_
  rw [(hd r).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.cosh_pos _).le (by linarith [hle r])

end RicciFlow.Analysis.EndVolumeRicciDerivative
