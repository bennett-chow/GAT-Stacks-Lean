/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.GrimReaper
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Material points on the grim reaper and the turning of their tangents

Source: *Turning of material tangents on the grim reaper* (Mean Curvature Flow, continuation),
`/threetheorems/mean-curvature-flow/continuation/translator.html`, sections `#theorem`,
`#motion`, `#angle` and `#error`.

For `-π/2 < x < π/2` the grim reaper of speed one is the moving graph
`G(x, t) = (x, t - log cos x)` in the plane (`graphPoint`, built on `grimReaper 1`).
Its unit tangent and upward unit normal are `T(x) = (cos x, sin x)` and
`n(x) = (-sin x, cos x)`. Indeed `∂ₓG = (1, tan x) = sec x · T(x)`.

At fixed `x` the point `G(x, t)` moves with the translation velocity `(0, 1)`, which is not
normal to the curve except at the tip `x = 0`: its tangential component is
`⟨(0, 1), T(x)⟩ = sin x`. A *material point* moving with normal velocity has a label
`x(t)` with `x' = -sin x cos x`, which cancels this tangential component and leaves the
velocity `cos x · n`. Equivalently `(tan x)' = -tan x`, so
`tan x(t) = e^{-t} tan x(0)`, and the solution is `x(t) = arctan (e^{-t} tan x₀)` (`label`).

## Main results

* `abs_label_lt`, `tan_label`, `label_zero`, `hasDerivAt_label`: the label stays in the strip,
  solves `tan x(t) = e^{-t} tan x₀`, starts at `x₀`, and has `x' = -sin x cos x`.
* `frame_orthonormal`: `T` and `n` are orthonormal.
* `hasDerivAt_graphPoint_x`: `∂ₓG = (cos x)⁻¹ • T(x)`, so `T` is the unit tangent.
* `hasDerivAt_graphPoint_label`: the material point `G(x(t), t)` has velocity `cos x(t) · n`,
  a normal vector. Its length `cos x` is the curvature of the graph: since `ds = sec x dx`,
  `D_s T = cos x · n`. That identification is a separate step, not proved here.
* `sin_turn`, `tendsto_sin_turn_div`: for `x₀ = π/4`, the sine of the turn
  `x(0) - x(t)` is `(1 - e^{-t}) / √(2 (1 + e^{-2t}))`, and this divided by `t` tends to `1/2`
  as `t ↓ 0`. Here the turn is of order `t`.
* `chordCost_sqrt`, `le_chordCost`, `chordCost_optimal`: the chord estimate
  `(5/2) h + 2t/h` equals `(9/2)√t` at the page's choice `h = √t`. Its minimum over `h > 0` is
  `2√(5t)`, attained for `t > 0` uniquely at `h = 2√(t/5)`. So the page's choice is not
  optimal (`9/2 > 2√5`), and the constant in the estimate improves to `2√5`. For `t = 0` the
  infimum over `h > 0` is `0` and is not attained.

The link of the velocity `cos x · n` with the mean curvature vector of
`RicciFlow.MeanCurvatureFlow.MeanCurvatureVector` is not formalized here.
-/

namespace RicciFlow.MeanCurvatureFlow.GrimReaperMaterial

open RicciFlow.MeanCurvatureFlow.GrimReaper Filter Topology

/-- The grim reaper of speed one as a moving plane curve: `G(x, t) = (x, t - log cos x)`.
It is meant on the strip `|x| < π / 2`, where `cos x > 0`. -/
noncomputable def graphPoint (x t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, grimReaper 1 x t]

/-- The unit tangent `T(x) = (cos x, sin x)` of the graph at the point with coordinate `x`.
Its direction angle is `x`, because the slope of the graph is `tan x`. -/
noncomputable def unitTangent (x : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos x, Real.sin x]

/-- The upward unit normal `n(x) = (-sin x, cos x)`: `T(x)` rotated by `+π/2`. On the strip its
second coordinate `cos x` is positive. -/
noncomputable def upwardNormal (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin x, Real.cos x]

/-- The label of a material point started at `x₀`: `x(t) = arctan (e^{-t} tan x₀)`, the
solution of `tan x(t) = e^{-t} tan x(0)`. For `|x₀| < π / 2` it starts at `x₀`
(`label_zero`). -/
noncomputable def label (x₀ t : ℝ) : ℝ := Real.arctan (Real.exp (-t) * Real.tan x₀)

/-- The label stays in the strip: `|x(t)| < π / 2` for every `t`, since `arctan` takes values
in `(-π/2, π/2)`. No hypothesis on `x₀` is needed. -/
theorem abs_label_lt (x₀ t : ℝ) : |label x₀ t| < Real.pi / 2 :=
  abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- `cos x(t) > 0`: the label stays where the graph is defined. -/
theorem cos_label_pos (x₀ t : ℝ) : 0 < Real.cos (label x₀ t) :=
  Real.cos_arctan_pos _

/-- The label law of `#motion`: `tan x(t) = e^{-t} tan x₀`. -/
theorem tan_label (x₀ t : ℝ) : Real.tan (label x₀ t) = Real.exp (-t) * Real.tan x₀ :=
  Real.tan_arctan _

/-- The label starts at `x₀` when `x₀` lies in the strip (`hx₀`, used by `arctan (tan x₀) = x₀`). -/
theorem label_zero {x₀ : ℝ} (hx₀ : |x₀| < Real.pi / 2) : label x₀ 0 = x₀ := by
  rw [label, neg_zero, Real.exp_zero, one_mul]
  exact Real.arctan_tan (abs_lt.mp hx₀).1 (abs_lt.mp hx₀).2

/-- The label solves `x' = -sin x cos x`. With `q = e^{-t} tan x₀ = tan x`, the chain rule
gives `x' = -q / (1 + q²)`, and `q / (1 + q²) = tan x cos² x = sin x cos x`. -/
theorem hasDerivAt_label (x₀ t : ℝ) :
    HasDerivAt (label x₀) (-Real.sin (label x₀ t) * Real.cos (label x₀ t)) t := by
  have hq : HasDerivAt (fun s => Real.exp (-s) * Real.tan x₀)
      (Real.exp (-t) * (-1) * Real.tan x₀) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const _
  refine hq.arctan.congr_deriv ?_
  rw [label, Real.sin_arctan, Real.cos_arctan,
    show Real.exp (-t) * (-1) * Real.tan x₀ = -(Real.exp (-t) * Real.tan x₀) by ring]
  generalize Real.exp (-t) * Real.tan x₀ = q
  have hs : 0 < √(1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : √(1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
  field_simp
  rw [hs2]

/-- `T(x)` and `n(x)` form an orthonormal frame: `⟨n, T⟩ = 0` and `‖T‖ = ‖n‖ = 1`. -/
theorem frame_orthonormal (x : ℝ) :
    inner ℝ (upwardNormal x) (unitTangent x) = 0 ∧ ‖unitTangent x‖ = 1 ∧
      ‖upwardNormal x‖ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [upwardNormal, unitTangent, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · simp [unitTangent, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  · simp [upwardNormal, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- A plane curve `r ↦ (a r, b r)` has velocity `(a', b')` when its coordinates do. -/
theorem hasDerivAt_vec2 {a b : ℝ → ℝ} {a' b' s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) :
    HasDerivAt (fun r => (!₂[a r, b r] : EuclideanSpace ℝ (Fin 2))) !₂[a', b'] s := by
  have h := (ha.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
    (hb.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
  convert h using 1
  · funext r
    ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

/-- The spatial derivative `∂ₓG = (1, tan x) = (cos x)⁻¹ • T(x)` on the strip (`hx` gives
`cos x > 0`, so the logarithm is differentiable and `tan x = sin x / cos x`). Thus `T` is the
unit tangent and the length element is `sec x dx`. -/
theorem hasDerivAt_graphPoint_x {x : ℝ} (t : ℝ) (hx : |x| < Real.pi / 2) :
    HasDerivAt (fun y => graphPoint y t) ((Real.cos x)⁻¹ • unitTangent x) x := by
  have hcos : 0 < Real.cos (1 * x) := cos_pos_of_abs_lt (by rwa [one_mul])
  refine (hasDerivAt_vec2 (hasDerivAt_id x)
    (hasDerivAt_grimReaper_x t hcos.ne')).congr_deriv ?_
  rw [one_mul] at hcos
  ext i
  fin_cases i
  · simp [unitTangent, hcos.ne']
  · simp [unitTangent, Real.tan_eq_sin_div_cos]
    field_simp

/-- **A material point moves normally.** The point `G(x(t), t)` with `x(t) = label x₀ t` has
velocity `cos x(t) · n(x(t))`. Indeed the velocity is
`(x', 1 + tan x · x') = (-sin x cos x, 1 - sin² x) = cos x · (-sin x, cos x)`, using
`x' = -sin x cos x` (`hasDerivAt_label`) and `cos x > 0` (`cos_label_pos`). By
`frame_orthonormal` this vector is perpendicular to the unit tangent `T(x(t))`. -/
theorem hasDerivAt_graphPoint_label (x₀ t : ℝ) :
    HasDerivAt (fun s => graphPoint (label x₀ s) s)
      (Real.cos (label x₀ t) • upwardNormal (label x₀ t)) t := by
  have hX := hasDerivAt_label x₀ t
  have hc := cos_label_pos x₀ t
  have hb : HasDerivAt (fun s => 1 * s - Real.log (Real.cos (1 * label x₀ s)) / 1)
      (1 * 1 - -Real.sin (1 * label x₀ t) * (1 * (-Real.sin (label x₀ t) *
        Real.cos (label x₀ t))) / Real.cos (1 * label x₀ t) / 1) t :=
    ((hasDerivAt_id t).const_mul 1).sub
      (((hX.const_mul 1).cos.log (by rw [one_mul]; exact hc.ne')).div_const 1)
  refine (hasDerivAt_vec2 hX hb).congr_deriv ?_
  ext i
  fin_cases i
  · simp [upwardNormal]
    ring
  · simp [upwardNormal]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (label x₀ t)]

/-- **The turn at `x₀ = π/4` (`#angle`).** With `q = e^{-t} = tan x(t)`,
`sin (π/4 - x(t)) = (√2/2)(cos x - sin x) = (1 - q) / √(2 (1 + q²))`, and `q² = e^{-2t}`.
This is the normal component of the initial tangent in the final splitting. -/
theorem sin_turn (t : ℝ) :
    Real.sin (Real.pi / 4 - label (Real.pi / 4) t) =
      (1 - Real.exp (-t)) / Real.sqrt (2 * (1 + Real.exp (-2 * t))) := by
  have he : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [label, Real.tan_pi_div_four, mul_one, Real.sin_sub, Real.sin_arctan, Real.cos_arctan,
    Real.sin_pi_div_four, Real.cos_pi_div_four, he,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  generalize Real.exp (-t) = q
  have hs : 0 < √(1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [h22]

/-- The closed form of the turn vanishes at `t = 0` and has derivative `1/2` there: the
numerator `1 - e^{-t}` has derivative `1` and the denominator equals `√4 = 2` at `0`. -/
theorem hasDerivAt_turnFormula :
    HasDerivAt (fun t => (1 - Real.exp (-t)) / Real.sqrt (2 * (1 + Real.exp (-2 * t))))
      (1 / 2) 0 := by
  have hN : HasDerivAt (fun t => 1 - Real.exp (-t)) (0 - Real.exp (-0) * (-1)) 0 :=
    (hasDerivAt_const 0 1).sub ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))
  have hA : HasDerivAt (fun t => 2 * (1 + Real.exp (-2 * t)))
      (2 * (0 + Real.exp (-2 * 0) * (-2 * 1))) 0 :=
    ((hasDerivAt_const 0 1).add ((Real.hasDerivAt_exp (-2 * 0)).comp 0
      ((hasDerivAt_id 0).const_mul (-2)))).const_mul 2
  have h4 : 2 * (1 + Real.exp (-2 * 0)) = 2 ^ 2 := by simp; norm_num
  have hD := hA.sqrt (by rw [h4]; norm_num)
  have hD0 : Real.sqrt (2 * (1 + Real.exp (-2 * 0))) = 2 := by
    rw [h4, Real.sqrt_sq (by norm_num)]
  refine (hN.div hD (by rw [hD0]; norm_num)).congr_deriv ?_
  rw [hD0]
  norm_num

/-- **The turn is of order `t`.** At `x₀ = π/4`, `sin (x(0) - x(t)) / t → 1/2` as `t ↓ 0`.
This is the difference quotient at `0` of the closed form in `sin_turn`. -/
theorem tendsto_sin_turn_div :
    Tendsto (fun t => Real.sin (Real.pi / 4 - label (Real.pi / 4) t) / t) (𝓝[>] 0)
      (𝓝 (1 / 2)) := by
  refine hasDerivAt_turnFormula.tendsto_slope_zero_right.congr fun t => ?_
  simp only [zero_add, neg_zero, Real.exp_zero, sub_self, zero_div, sub_zero, smul_eq_mul]
  rw [sin_turn, inv_mul_eq_div]

/-- **The page's choice `h = √t` (`#error`).** The chord estimate `(5/2) h + 2t/h` (bending
cost plus motion cost) equals `(9/2)√t` at `h = √t`. The identity `t / √t = √t` holds for every
real `t` (for `t ≤ 0` both sides are `0` in Lean), so no sign hypothesis is needed. -/
theorem chordCost_sqrt (t : ℝ) :
    5 / 2 * Real.sqrt t + 2 * t / Real.sqrt t = 9 / 2 * Real.sqrt t := by
  rw [mul_div_assoc, Real.div_sqrt]
  ring

/-- **AM–GM lower bound for the chord estimate.** For `t ≥ 0` and `h > 0`,
`(5/2) h + 2t/h ≥ 2√(5t)`. Multiplying by `h > 0` (hypothesis `hh`), this is
`(5/2) h² - 2h√(5t) + 2t = (1/10)(5h - 2√(5t))² ≥ 0`, using `√(5t)² = 5t` (hypothesis `ht`). -/
theorem le_chordCost {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) :
    2 * Real.sqrt (5 * t) ≤ 5 / 2 * h + 2 * t / h := by
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 5 * t)
  have key : 2 * Real.sqrt (5 * t) * h ≤ 5 / 2 * h ^ 2 + 2 * t := by
    nlinarith [sq_nonneg (5 * h - 2 * Real.sqrt (5 * t))]
  rw [show 5 / 2 * h + 2 * t / h = (5 / 2 * h ^ 2 + 2 * t) / h by field_simp]
  rwa [le_div_iff₀ hh]

/-- **The minimum is attained at `h = 2√(t/5)`.** With `r = √(t/5)`, both costs equal `5r` and
`√(5t) = 5r`. For `t > 0` the point `h = 2√(t/5)` is positive and `le_chordCost` shows it is
a minimizer. The minimizer reading is only for `t > 0`. For `t ≤ 0` both sides are `0`, but
only because of Lean's `√` and total-division conventions at `h = 0`. At `t = 0` the
infimum over `h > 0` is `0` and is not attained. -/
theorem chordCost_optimal (t : ℝ) :
    5 / 2 * (2 * Real.sqrt (t / 5)) + 2 * t / (2 * Real.sqrt (t / 5)) =
      2 * Real.sqrt (5 * t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [Real.sqrt_eq_zero'.mpr (by linarith), Real.sqrt_eq_zero'.mpr (by linarith)]
    simp
  · have hr : 0 < Real.sqrt (t / 5) := Real.sqrt_pos.mpr (by positivity)
    have hr2 : Real.sqrt (t / 5) ^ 2 = t / 5 := Real.sq_sqrt (by positivity)
    have h5 : Real.sqrt (5 * t) = 5 * Real.sqrt (t / 5) := by
      rw [show 5 * t = 5 ^ 2 * (t / 5) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h5]
    field_simp
    nlinarith [hr2]

end RicciFlow.MeanCurvatureFlow.GrimReaperMaterial
