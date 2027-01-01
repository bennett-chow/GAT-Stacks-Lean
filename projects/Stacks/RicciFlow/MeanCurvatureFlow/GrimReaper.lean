/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The grim reaper solves graphical curve shortening

Source: *The grim reaper* (Mean Curvature Flow, curve shortening in the plane),
`/threetheorems/mean-curvature-flow/curve-shortening-flow/grim-reaper.html#graph`,
with the derivation at `#derive`. The same curve with `c = 1` appears on
`/threetheorems/mean-curvature-flow/continuation/translator.html#theorem`.

A plane curve given as a graph `y = u(x, t)` moves by curve shortening when its normal
speed equals its curvature. The upward normal speed is `u_t / √(1 + u_x²)` and the
signed curvature is `u_xx / (1 + u_x²)^{3/2}`, so the equation is
`u_t = u_xx / (1 + u_x²)`.

For a speed `c > 0` the grim reaper is `u(x, t) = c t - (1 / c) log cos (c x)` on the
strip `|x| < π / (2c)` (for `c ≠ 0` in general, the strip is `|x| < π / (2|c|)`). Here
`u_x = tan (c x)`, `u_xx = c sec² (c x)` and `1 + u_x² = sec² (c x)`, so the right side
equals `c = u_t`: the graph translates upward with speed `c` and moves by curve shortening.
We state the strip as `|c x| < π / 2`, which covers every real `c`; the identity also holds
for `c ≤ 0`. Negative `c` gives the downward translator with the reflected profile,
`u_{-c} = -u_c`; for `c = 0`, Lean's convention `1 / 0 = 0` makes `u ≡ 0`, the stationary
line.

## Main results

* `grimReaper`: the function `u`.
* `grimReaper_curveShortening`: `u(·, t)` is `C²` at `x` and `u_t = u_xx / (1 + u_x²)`.
* `hasDerivAt_grimReaper_x`, `hasDerivAt_deriv_grimReaper_x`: `u_x` and `u_xx`.
-/

namespace RicciFlow.MeanCurvatureFlow.GrimReaper

/-- The grim reaper of speed `c`: `u(x, t) = c t - log (cos (c x)) / c`.
It is meant on the strip `|c x| < π / 2`, where `cos (c x) > 0`. With `c = 1` it is
`t - log cos x` on `|x| < π / 2`, the curve of the source pages. -/
noncomputable def grimReaper (c x t : ℝ) : ℝ :=
  c * t - Real.log (Real.cos (c * x)) / c

/-- On the strip `|c x| < π / 2` the angle `c x` lies in `(-π / 2, π / 2)`, so `cos (c x) > 0`.
This is what keeps the logarithm in `grimReaper` real and smooth. -/
theorem cos_pos_of_abs_lt {c x : ℝ} (hx : |c * x| < Real.pi / 2) : 0 < Real.cos (c * x) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le (c * x)], by linarith [le_abs_self (c * x)]⟩

/-- The slope of a time slice: where `cos (c x) ≠ 0`, the derivative of `x ↦ u(x, t)` is
`u_x = tan (c x)`. The factor `c` from the chain rule cancels the factor `1 / c` in `u`. -/
theorem hasDerivAt_grimReaper_x {c x : ℝ} (t : ℝ) (hx : Real.cos (c * x) ≠ 0) :
    HasDerivAt (fun y => grimReaper c y t) (Real.tan (c * x)) x := by
  have h : HasDerivAt (fun y => c * t - Real.log (Real.cos (c * y)) / c)
      (0 - -Real.sin (c * x) * (c * 1) / Real.cos (c * x) / c) x :=
    (hasDerivAt_const x (c * t)).sub
      ((((hasDerivAt_id' x).const_mul c).cos.log hx).div_const c)
  refine h.congr_deriv ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Real.tan_eq_sin_div_cos]
    field_simp
    ring

/-- The second space derivative: `u_xx = c / cos² (c x)` on the strip `|c x| < π / 2`.
The first derivative agrees with `y ↦ tan (c y)` near `x`, since `cos (c y) > 0` there. -/
theorem hasDerivAt_deriv_grimReaper_x {c x : ℝ} (t : ℝ) (hx : |c * x| < Real.pi / 2) :
    HasDerivAt (fun y => deriv (fun z => grimReaper c z t) y)
      (c / Real.cos (c * x) ^ 2) x := by
  have hcos : 0 < Real.cos (c * x) := cos_pos_of_abs_lt hx
  have hc : Continuous fun y => Real.cos (c * y) := by fun_prop
  have hev : ∀ᶠ y in nhds x, 0 < Real.cos (c * y) :=
    continuousAt_const.eventually_lt hc.continuousAt hcos
  have heq : (fun y => deriv (fun z => grimReaper c z t) y) =ᶠ[nhds x]
      fun y => Real.tan (c * y) :=
    hev.mono fun y hy => (hasDerivAt_grimReaper_x t hy.ne').deriv
  have htan := (Real.hasDerivAt_tan hcos.ne').comp x ((hasDerivAt_id x).const_mul c)
  refine (htan.congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [mul_one]
  ring

/-- **The grim reaper solves graphical curve shortening.**

A graph `y = u(x, t)` moves by curve shortening when its vertical speed is
`u_t = u_xx / (1 + u_x²)`. This is the normal speed `u_t / √(1 + u_x²)` set equal to the
signed curvature `u_xx / (1 + u_x²)^{3/2}` of the graph.

For `u = grimReaper c`, on the strip `|c x| < π / 2` (hypothesis `hx`, which keeps
`cos (c x) > 0`), we have `u_x = tan (c x)`, `u_xx = c / cos² (c x)` and
`1 + u_x² = 1 / cos² (c x)`, so the right side is `c = u_t`. The first conjunct says that
`u(·, t)` is `C²` at `x`, so the derivatives on the right are genuine and not junk values. -/
theorem grimReaper_curveShortening (c x t : ℝ) (hx : |c * x| < Real.pi / 2) :
    ContDiffAt ℝ 2 (fun y => grimReaper c y t) x ∧
      HasDerivAt (fun s => grimReaper c x s)
        (deriv (fun y => deriv (fun z => grimReaper c z t) y) x /
          (1 + deriv (fun z => grimReaper c z t) x ^ 2)) t := by
  have hcos : 0 < Real.cos (c * x) := cos_pos_of_abs_lt hx
  refine ⟨?_, ?_⟩
  · have h : ContDiffAt ℝ 2 (fun y => Real.cos (c * y)) x := by fun_prop
    exact contDiffAt_const.sub ((h.log hcos.ne').div_const c)
  · rw [(hasDerivAt_deriv_grimReaper_x t hx).deriv, (hasDerivAt_grimReaper_x t hcos.ne').deriv]
    have ht : HasDerivAt (fun s => grimReaper c x s) (c * 1) t :=
      ((hasDerivAt_id t).const_mul c).sub_const _
    convert ht using 1
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    simp [Real.cos_sq_add_sin_sq]

end RicciFlow.MeanCurvatureFlow.GrimReaper
