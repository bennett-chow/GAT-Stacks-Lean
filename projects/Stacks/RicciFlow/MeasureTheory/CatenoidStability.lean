/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.TwoCatenoids
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The stability threshold of a catenoid

Source: DG Stacks, geometric measure theory, "Catenoid stability"
(`/threetheorems/geometric-measure-theory/catenoid-stability.html`); the threshold `h*` is the
one of "Two catenoids for the same rings" (`catenoid.html`, module
`RicciFlow.MeasureTheory.TwoCatenoids`).

**Setting.** The catenoid of neck radius `a > 0` is `(a s, a cosh s cos θ, a cosh s sin θ)`.
Its metric is `a² cosh² s (ds² + dθ²)`, its principal curvatures are `± 1/(a cosh² s)`, so
`|A|² = 2/(a² cosh⁴ s)`. For a rotationally symmetric normal speed `φ(s)` on the strip
`|s| ≤ h` the second variation of area `∫ |∇φ|² - |A|² φ² dA` is `2π · Q h φ` with
`Q h φ = ∫_{-h}^{h} φ'(s)² - 2 φ(s)² / cosh² s ds` (`secondVariation`; the factor `2π` is
dropped). The factor `2` is `|A|² a² cosh² s = 2/cosh² s`: both principal curvatures count.

**Jacobi field of dilation.** The normal speed of the dilation `x ↦ λ x` at `λ = 1` is
`a e(s)` with `e(s) = 1 - s tanh s = g(s)/cosh s`, `g(s) = cosh s - s sinh s`
(`jacobiField`). It solves the Jacobi equation `e'' + (2/cosh² s) e = 0`, with
`e' = -tanh s - s/cosh² s`. It is even and strictly decreasing on `[0, ∞)`; it is positive
for `|s| < h*`, vanishes at `±h*` and is negative for `|s| > h*`, where `h* tanh h* = 1`
(`jacobiField_spec`).

**Instability above `h*`.** For `h > 0` put `ψ = e - e(h)`, so `ψ(±h) = 0`. Integrating by parts,
`∫ ψ'² = -∫ ψ e'' = ∫ (2/cosh²) e ψ`, hence `Q h ψ = 2 e(h) I(h)` with
`I(h) = ∫_{-h}^{h} (e - e(h))/cosh² = h/cosh² h + 2h tanh² h - tanh h > 0`
(`secondVariation_dilation`). For `h > h*` we have `e(h) < 0`, so `Q h ψ < 0`
(`unstable_of_hStar_lt`); at `h = h*`, `ψ = e` and `Q h* e = 0` (`secondVariation_hStar`).

**Stability below `h*`.** For `0 < h < h*` the function `e` is positive on `[-h, h]`. For a
`C¹` speed `φ` with `φ(±h) = 0` write `u = φ/e`. Picone's identity
`φ'² - 2φ²/cosh² = e² u'² + (φ² e'/e)'` (`picone`) integrates to
`Q h φ = ∫ e² u'² ≥ 0`, the boundary term vanishing at `±h` (`stable_of_lt_hStar`).
The theorem asks for `φ` to be `C¹` on all of `ℝ`; this loses nothing, since any `C¹` function
on `[-h, h]` extends to `ℝ` by its affine tangent at each endpoint (with the one-sided
derivative), and the integral sees only `[-h, h]`.

**Scope.** These are the radial statements: nonnegativity below `h*` for radial speeds with zero
boundary data, a negative direction above `h*`, and one nonzero null field at `h*`. The full
theorem of `catenoid-stability.html#result` also needs strict positivity below `h*`,
nonnegativity and uniqueness of the kernel at `h*`, and the angular terms. Those are written
steps, not formalized here.

So the same `h*` that marks the widest ring separation for two catenoids marks the loss of
stability.
-/

namespace RicciFlow.MeasureTheory.CatenoidStability

open Real Set intervalIntegral
open RicciFlow.MeasureTheory.TwoCatenoids (g hStar hStar_spec g_pos_of_lt g_neg_of_lt g_hStar)

/-- The Jacobi field of dilation `e(s) = 1 - s tanh s`. The dilation of the catenoid of neck
radius `a` has normal speed `a e(s)` at the point of height `x = a s`. -/
noncomputable def jacobiField (s : ℝ) : ℝ := 1 - s * Real.tanh s

/-- The rotationally symmetric second variation of area on the strip `|s| ≤ h`:
`Q h φ = ∫_{-h}^{h} φ'(s)² - 2 φ(s)²/cosh² s ds`. It equals `(2π)⁻¹ ∫ |∇φ|² - |A|² φ² dA`
for the normal speed `φ(s)`, since `dA = a² cosh² s ds dθ`, `|∇φ|² = φ'²/(a² cosh² s)` and
`|A|² = 2/(a² cosh⁴ s)`. -/
noncomputable def secondVariation (h : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ s in -h..h, deriv φ s ^ 2 - 2 * φ s ^ 2 / Real.cosh s ^ 2

/-- `tanh' = 1/cosh²`, from `tanh = sinh/cosh` and `cosh² - sinh² = 1`. -/
theorem hasDerivAt_tanh (s : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh s ^ 2) s := by
  have hc := (Real.cosh_pos s).ne'
  have e : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext fun t => tanh_eq_sinh_div_cosh t
  rw [e]
  refine ((Real.hasDerivAt_sinh s).div (Real.hasDerivAt_cosh s) hc).congr_deriv ?_
  rw [← Real.cosh_sq_sub_sinh_sq s]
  ring

/-- `tanh` is continuous. -/
theorem continuous_tanh : Continuous Real.tanh :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_tanh s).continuousAt

/-- `tanh s > 0` for `s > 0`. -/
theorem tanh_pos {s : ℝ} (hs : 0 < s) : 0 < Real.tanh s := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hs) (Real.cosh_pos s)

/-- `e' = -tanh s - s/cosh² s`. -/
theorem hasDerivAt_jacobiField (s : ℝ) :
    HasDerivAt jacobiField (-Real.tanh s - s / Real.cosh s ^ 2) s := by
  change HasDerivAt (fun t => 1 - t * Real.tanh t) _ s
  refine (((hasDerivAt_id' (x := s)).mul (hasDerivAt_tanh s)).const_sub 1).congr_deriv ?_
  ring

/-- `(-tanh s - s/cosh² s)' = -2 e(s)/cosh² s`: the Jacobi equation `e'' = -(2/cosh²) e`. -/
theorem hasDerivAt_jacobiField_deriv (s : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.tanh t - t / Real.cosh t ^ 2)
      (-2 * jacobiField s / Real.cosh s ^ 2) s := by
  have hc := (Real.cosh_pos s).ne'
  have h2 : HasDerivAt (fun t => Real.cosh t ^ 2) (2 * Real.cosh s * Real.sinh s) s := by
    refine ((Real.hasDerivAt_cosh s).fun_pow 2).congr_deriv ?_
    norm_num
  refine ((hasDerivAt_tanh s).neg.sub ((hasDerivAt_id' (x := s)).div h2
    (pow_ne_zero 2 hc))).congr_deriv ?_
  rw [jacobiField, tanh_eq_sinh_div_cosh, ← Real.cosh_sq_sub_sinh_sq s]
  field_simp
  ring

/-- `deriv e` is the explicit function `-tanh s - s/cosh² s`. -/
theorem deriv_jacobiField :
    deriv jacobiField = fun t : ℝ => -Real.tanh t - t / Real.cosh t ^ 2 :=
  funext fun t => (hasDerivAt_jacobiField t).deriv

/-- `e` is continuous. -/
theorem continuous_jacobiField : Continuous jacobiField :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_jacobiField s).continuousAt

/-- `e'` is continuous. -/
theorem continuous_jacobiField_deriv :
    Continuous fun t : ℝ => -Real.tanh t - t / Real.cosh t ^ 2 :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_jacobiField_deriv s).continuousAt

/-- `e` is `C¹`. -/
theorem contDiff_jacobiField : ContDiff ℝ 1 jacobiField := by
  refine contDiff_one_iff_deriv.2 ⟨fun s => (hasDerivAt_jacobiField s).differentiableAt, ?_⟩
  rw [deriv_jacobiField]
  exact continuous_jacobiField_deriv

/-- `e` is even, since `tanh` is odd. -/
theorem jacobiField_neg (s : ℝ) : jacobiField (-s) = jacobiField s := by
  simp [jacobiField, Real.tanh_neg]

/-- `e(|s|) = e(s)`. -/
theorem jacobiField_abs (s : ℝ) : jacobiField |s| = jacobiField s := by
  rcases abs_choice s with h | h <;> rw [h]
  exact jacobiField_neg s

/-- `e = g/cosh` with `g = cosh - s sinh`. -/
theorem jacobiField_eq (s : ℝ) : jacobiField s = g s / Real.cosh s := by
  have hc := (Real.cosh_pos s).ne'
  rw [jacobiField, g, tanh_eq_sinh_div_cosh]
  field_simp

/-- `e(s) > 0` for `|s| < h*`: `e(s) = e(|s|) = g(|s|)/cosh |s|` and `g > 0` on `[0, h*)`. -/
theorem jacobiField_pos_of_abs_lt {s : ℝ} (hs : |s| < hStar) : 0 < jacobiField s := by
  rw [← jacobiField_abs, jacobiField_eq]
  exact div_pos (g_pos_of_lt (abs_nonneg s) hs) (Real.cosh_pos _)

/-- `e(h*) = g(h*)/cosh h* = 0`. -/
theorem jacobiField_hStar : jacobiField hStar = 0 := by
  rw [jacobiField_eq, g_hStar, zero_div]

/-- `e(s) < 0` for `|s| > h*`, as `g < 0` on `(h*, ∞)`. -/
theorem jacobiField_lt_zero_of_lt_abs {s : ℝ} (hs : hStar < |s|) : jacobiField s < 0 := by
  rw [← jacobiField_abs, jacobiField_eq]
  exact div_neg_of_neg_of_pos (g_neg_of_lt hs) (Real.cosh_pos _)

/-- The Jacobi field of dilation: `e = g/cosh`, `e' = -tanh - s/cosh²`,
`e'' = -2e/cosh²` (so `e'' + (2/cosh²) e = 0`), `e` is even, strictly decreasing on `[0, ∞)`,
positive for `|s| < h*`, zero at `h*` and negative for `|s| > h*`. The signs come from those of
`g` (module `TwoCatenoids`) and `cosh > 0`; monotonicity from `e' < 0` for `s > 0`. -/
theorem jacobiField_spec :
    (∀ s : ℝ, jacobiField s = g s / Real.cosh s) ∧
    (∀ s : ℝ, HasDerivAt jacobiField (-Real.tanh s - s / Real.cosh s ^ 2) s) ∧
    (∀ s : ℝ, HasDerivAt (fun t : ℝ => -Real.tanh t - t / Real.cosh t ^ 2)
      (-2 * jacobiField s / Real.cosh s ^ 2) s) ∧
    (∀ s : ℝ, deriv (deriv jacobiField) s + 2 * jacobiField s / Real.cosh s ^ 2 = 0) ∧
    (∀ s : ℝ, jacobiField (-s) = jacobiField s) ∧
    StrictAntiOn jacobiField (Set.Ici 0) ∧
    (∀ s : ℝ, |s| < hStar → 0 < jacobiField s) ∧
    jacobiField hStar = 0 ∧
    (∀ s : ℝ, hStar < |s| → jacobiField s < 0) := by
  refine ⟨jacobiField_eq, hasDerivAt_jacobiField, hasDerivAt_jacobiField_deriv, fun s => ?_,
    jacobiField_neg, ?_, fun _ hs => jacobiField_pos_of_abs_lt hs, jacobiField_hStar,
    fun _ hs => jacobiField_lt_zero_of_lt_abs hs⟩
  · rw [deriv_jacobiField, (hasDerivAt_jacobiField_deriv s).deriv]
    ring
  · refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      continuous_jacobiField.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    have hx' : (0 : ℝ) < x := hx
    rw [deriv_jacobiField]
    have := tanh_pos hx'
    have := div_pos hx' (pow_pos (Real.cosh_pos x) 2)
    linarith

/-! ### Instability above `h*`: the test function `e - e(h)` -/

/-- `I(h) = ∫_{-h}^{h} (e(s) - e(h))/cosh² s ds = h/cosh² h + 2h tanh² h - tanh h`.
An antiderivative of `(e - c)/cosh²` is `-e'/2 - c tanh = (tanh s + s/cosh² s)/2 - c tanh s`,
by the Jacobi equation `e'' = -2e/cosh²`; it is odd, and `c = e(h) = 1 - h tanh h`. -/
theorem integral_jacobiField_sub (h : ℝ) :
    (∫ s in -h..h, (jacobiField s - jacobiField h) / Real.cosh s ^ 2) =
      h / Real.cosh h ^ 2 + 2 * h * Real.tanh h ^ 2 - Real.tanh h := by
  have hG : ∀ s, HasDerivAt
      (fun t : ℝ => -(-Real.tanh t - t / Real.cosh t ^ 2) / 2 - jacobiField h * Real.tanh t)
      ((jacobiField s - jacobiField h) / Real.cosh s ^ 2) s := fun s =>
    (((hasDerivAt_jacobiField_deriv s).neg.div_const 2).sub
      ((hasDerivAt_tanh s).const_mul (jacobiField h))).congr_deriv (by ring)
  have hcont : Continuous fun s => (jacobiField s - jacobiField h) / Real.cosh s ^ 2 :=
    (continuous_jacobiField.sub continuous_const).div
      (Real.continuous_cosh.pow 2) fun s => pow_ne_zero 2 (Real.cosh_pos s).ne'
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hG s) (hcont.intervalIntegrable _ _)]
  simp only [jacobiField, Real.tanh_neg, Real.cosh_neg]
  ring

/-- `I(h) > 0` for `h > 0`. Write `K(t) = t/cosh² t + 2t tanh² t - tanh t = -e'(t) - 2 e(t) tanh t`;
then `K(0) = 0` and `K'(t) = -2 e'(t) tanh t = 2 tanh t (tanh t + t/cosh² t) > 0` for `t > 0`
(the terms `±2e/cosh²` cancel by the Jacobi equation). -/
theorem dilation_integral_pos {h : ℝ} (hh : 0 < h) :
    0 < h / Real.cosh h ^ 2 + 2 * h * Real.tanh h ^ 2 - Real.tanh h := by
  let K : ℝ → ℝ := fun t => t / Real.cosh t ^ 2 + 2 * t * Real.tanh t ^ 2 - Real.tanh t
  have hK : ∀ t, HasDerivAt K (2 * Real.tanh t * (Real.tanh t + t / Real.cosh t ^ 2)) t := by
    intro t
    have e : K = fun t =>
        -(-Real.tanh t - t / Real.cosh t ^ 2) - 2 * jacobiField t * Real.tanh t := by
      funext t
      simp only [K, jacobiField]
      ring
    rw [e]
    exact ((hasDerivAt_jacobiField_deriv t).neg.sub
      (((hasDerivAt_jacobiField t).const_mul 2).mul (hasDerivAt_tanh t))).congr_deriv (by ring)
  have hmono : StrictMonoOn K (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun t => (hK t).continuousAt).continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    have hx' : (0 : ℝ) < x := hx
    rw [(hK x).deriv]
    have := tanh_pos hx'
    have := div_pos hx' (pow_pos (Real.cosh_pos x) 2)
    positivity
  have h0 : K 0 = 0 := by simp [K]
  change 0 < K h
  rw [← h0]
  exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hh.le) hh

/-- `Q h (e - e(h)) = 2 e(h) I(h)`. With `ψ = e - e(h)` and `F = ψ e'` we have
`F' = e'² + ψ e'' = e'² - 2 e ψ/cosh²`, so `ψ'² - 2ψ²/cosh² = F' + 2 e(h) ψ/cosh²`
(as `e - ψ = e(h)`), and `F(±h) = 0` because `ψ(±h) = 0` (`e` is even). -/
theorem secondVariation_sub (h : ℝ) :
    secondVariation h (fun s => jacobiField s - jacobiField h) =
      2 * jacobiField h * ∫ s in -h..h, (jacobiField s - jacobiField h) / Real.cosh s ^ 2 := by
  have hd : deriv (fun s => jacobiField s - jacobiField h) =
      fun t => -Real.tanh t - t / Real.cosh t ^ 2 :=
    funext fun t => ((hasDerivAt_jacobiField t).sub_const _).deriv
  have hF : ∀ s, HasDerivAt
      (fun t => (jacobiField t - jacobiField h) * (-Real.tanh t - t / Real.cosh t ^ 2))
      ((-Real.tanh s - s / Real.cosh s ^ 2) ^ 2
        - 2 * (jacobiField s - jacobiField h) ^ 2 / Real.cosh s ^ 2
        - 2 * jacobiField h * ((jacobiField s - jacobiField h) / Real.cosh s ^ 2)) s :=
    fun s => (((hasDerivAt_jacobiField s).sub_const _).mul
      (hasDerivAt_jacobiField_deriv s)).congr_deriv (by ring)
  have c1 := continuous_jacobiField
  have c2 := continuous_tanh
  have hc2 : ∀ x : ℝ, Real.cosh x ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (Real.cosh_pos x).ne'
  have hiD : IntervalIntegrable (fun s => (-Real.tanh s - s / Real.cosh s ^ 2) ^ 2
        - 2 * (jacobiField s - jacobiField h) ^ 2 / Real.cosh s ^ 2
        - 2 * jacobiField h * ((jacobiField s - jacobiField h) / Real.cosh s ^ 2))
      MeasureTheory.volume (-h) h :=
    Continuous.intervalIntegrable (by fun_prop (disch := exact hc2 _)) _ _
  have hiI : IntervalIntegrable (fun s => 2 * jacobiField h *
      ((jacobiField s - jacobiField h) / Real.cosh s ^ 2)) MeasureTheory.volume (-h) h :=
    Continuous.intervalIntegrable (by fun_prop (disch := exact hc2 _)) _ _
  have hD := integral_eq_sub_of_hasDerivAt (fun s _ => hF s) hiD
  simp only [jacobiField_neg, sub_self, zero_mul] at hD
  have hsum := integral_add hiD hiI
  rw [hD, zero_add] at hsum
  simp only [secondVariation, hd]
  rw [← integral_const_mul, ← hsum]
  congr 1
  funext s
  ring

/-- Second variation along the dilation field, for `h > 0`: with `ψ = e - e(h)` (so
`ψ(±h) = 0`), `I(h) = ∫_{-h}^{h} (e - e(h))/cosh² = h/cosh² h + 2h tanh² h - tanh h > 0` and
`Q h ψ = 2 e(h) I(h)`. The hypothesis `h > 0` is used only for `I(h) > 0`. -/
theorem secondVariation_dilation (h : ℝ) (hh : 0 < h) :
    (∫ s in -h..h, (jacobiField s - jacobiField h) / Real.cosh s ^ 2) =
        h / Real.cosh h ^ 2 + 2 * h * Real.tanh h ^ 2 - Real.tanh h ∧
      0 < h / Real.cosh h ^ 2 + 2 * h * Real.tanh h ^ 2 - Real.tanh h ∧
      secondVariation h (fun s => jacobiField s - jacobiField h) =
        2 * jacobiField h * (h / Real.cosh h ^ 2 + 2 * h * Real.tanh h ^ 2 - Real.tanh h) :=
  ⟨integral_jacobiField_sub h, dilation_integral_pos hh, by
    rw [secondVariation_sub, integral_jacobiField_sub]⟩

/-- Instability for `h > h*`: the `C¹` speed `ψ = e - e(h)` vanishes at `±h` and has
`Q h ψ = 2 e(h) I(h) < 0`, because `e(h) < 0` (as `h > h*`) and `I(h) > 0` (as `h > 0`). -/
theorem unstable_of_hStar_lt (h : ℝ) (hh : hStar < h) :
    ContDiff ℝ 1 (fun s => jacobiField s - jacobiField h) ∧
      (fun s => jacobiField s - jacobiField h) (-h) = 0 ∧
      (fun s => jacobiField s - jacobiField h) h = 0 ∧
      secondVariation h (fun s => jacobiField s - jacobiField h) < 0 := by
  have hpos : 0 < h := hStar_spec.1.trans hh
  have hJ : jacobiField h < 0 := jacobiField_lt_zero_of_lt_abs (by rwa [abs_of_pos hpos])
  obtain ⟨-, hI, hQ⟩ := secondVariation_dilation h hpos
  refine ⟨contDiff_jacobiField.sub contDiff_const, by simp [jacobiField_neg], by simp, ?_⟩
  rw [hQ]
  exact mul_neg_of_neg_of_pos (by linarith) hI

/-- The neutral case `h = h*`: `e` is `C¹`, `e(0) = 1` (so `e ≠ 0`), `e(±h*) = 0`, and
`Q h* e = 2 e(h*) I(h*) = 0`. -/
theorem secondVariation_hStar :
    ContDiff ℝ 1 jacobiField ∧ jacobiField 0 = 1 ∧ jacobiField (-hStar) = 0 ∧
      jacobiField hStar = 0 ∧ secondVariation hStar jacobiField = 0 := by
  have e : (fun s => jacobiField s - jacobiField hStar) = jacobiField := by
    funext s
    rw [jacobiField_hStar, sub_zero]
  have hQ := (secondVariation_dilation hStar hStar_spec.1).2.2
  rw [e] at hQ
  refine ⟨contDiff_jacobiField, by simp [jacobiField], by rw [jacobiField_neg, jacobiField_hStar],
    jacobiField_hStar, ?_⟩
  rw [hQ, jacobiField_hStar]
  ring

/-! ### Stability below `h*`: Picone's identity -/

/-- `e' = -tanh s - s/cosh² s` as a named function. -/
noncomputable def jacobiDeriv (s : ℝ) : ℝ := -Real.tanh s - s / Real.cosh s ^ 2

/-- `e'` is continuous. -/
theorem continuous_jacobiDeriv : Continuous jacobiDeriv := continuous_jacobiField_deriv

/-- Picone's identity in derivative form. Where `e(s) ≠ 0` and `φ'(s) = φ'`, the function
`F = φ² e'/e` has derivative `φ'² - 2φ²/cosh² - e² u'²`, where
`u' = (φ' e - φ e')/e²` is the derivative of `u = φ/e`. The Jacobi equation `e'' = -2e/cosh²`
produces the term `-2φ²/cosh²`. -/
theorem picone {φ : ℝ → ℝ} {φ' s : ℝ} (hφ : HasDerivAt φ φ' s) (hJ : jacobiField s ≠ 0) :
    HasDerivAt (fun t => φ t ^ 2 * jacobiDeriv t / jacobiField t)
      (φ' ^ 2 - 2 * φ s ^ 2 / Real.cosh s ^ 2 - jacobiField s ^ 2 *
        ((φ' * jacobiField s - φ s * jacobiDeriv s) / jacobiField s ^ 2) ^ 2) s := by
  have hc := (Real.cosh_pos s).ne'
  refine (((hφ.fun_pow 2).mul (hasDerivAt_jacobiField_deriv s)).div
    (hasDerivAt_jacobiField s) hJ).congr_deriv ?_
  simp only [jacobiDeriv, Pi.mul_apply]
  field_simp
  ring

/-- Stability for `0 < h < h*`: for a `C¹` speed `φ` with `φ(±h) = 0`,
`Q h φ = ∫_{-h}^{h} e² ((φ/e)')² ≥ 0`. Here `e > 0` on `[-h, h]` because `h < h*`, so
`u = φ/e` is `C¹` there; integrating Picone's identity, the boundary term `φ² e'/e` vanishes
at `±h` by `φ(±h) = 0`. The hypothesis `0 < h` orients the interval for the sign. -/
theorem stable_of_lt_hStar (h : ℝ) (φ : ℝ → ℝ) (hh : 0 < h) (hhs : h < hStar)
    (hφ : ContDiff ℝ 1 φ) (h₁ : φ (-h) = 0) (h₂ : φ h = 0) :
    secondVariation h φ =
        (∫ s in -h..h, jacobiField s ^ 2 * deriv (fun t => φ t / jacobiField t) s ^ 2) ∧
      0 ≤ secondVariation h φ := by
  obtain ⟨hdiff, hcont⟩ := contDiff_one_iff_deriv.1 hφ
  have hle : -h ≤ h := by linarith
  have hne : ∀ s ∈ uIcc (-h) h, jacobiField s ≠ 0 := fun s hs => by
    rw [uIcc_of_le hle] at hs
    exact (jacobiField_pos_of_abs_lt ((abs_le.2 hs).trans_lt hhs)).ne'
  have hne2 : ∀ s ∈ uIcc (-h) h, jacobiField s ^ 2 ≠ 0 := fun s hs => pow_ne_zero 2 (hne s hs)
  have hc2 : ∀ x : ℝ, Real.cosh x ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (Real.cosh_pos x).ne'
  have hu : ∀ s ∈ uIcc (-h) h, deriv (fun t => φ t / jacobiField t) s =
      (deriv φ s * jacobiField s - φ s * jacobiDeriv s) / jacobiField s ^ 2 := fun s hs =>
    ((hdiff s).hasDerivAt.div (hasDerivAt_jacobiField s) (hne s hs)).deriv
  have c1 := continuous_jacobiField
  have c2 := continuous_jacobiDeriv
  have c3 := hdiff.continuous
  have hE : ContinuousOn (fun s => jacobiField s ^ 2 *
      ((deriv φ s * jacobiField s - φ s * jacobiDeriv s) / jacobiField s ^ 2) ^ 2)
      (uIcc (-h) h) := by
    fun_prop (disch := first | exact hne2 | exact hc2 _)
  have hD : ContinuousOn (fun s => deriv φ s ^ 2 - 2 * φ s ^ 2 / Real.cosh s ^ 2 -
      jacobiField s ^ 2 *
        ((deriv φ s * jacobiField s - φ s * jacobiDeriv s) / jacobiField s ^ 2) ^ 2)
      (uIcc (-h) h) := by
    fun_prop (disch := first | exact hne2 | exact hc2 _ | exact fun x _ => hc2 x)
  have hFTC := integral_eq_sub_of_hasDerivAt
    (fun s hs => picone (hdiff s).hasDerivAt (hne s hs)) hD.intervalIntegrable
  simp only [h₁, h₂, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_div, sub_self] at hFTC
  have key : secondVariation h φ = ∫ s in -h..h, jacobiField s ^ 2 *
      ((deriv φ s * jacobiField s - φ s * jacobiDeriv s) / jacobiField s ^ 2) ^ 2 := by
    rw [secondVariation, ← zero_add (∫ s in -h..h, jacobiField s ^ 2 * _), ← hFTC,
      ← integral_add hD.intervalIntegrable hE.intervalIntegrable]
    congr 1
    funext s
    ring
  have key2 : secondVariation h φ =
      ∫ s in -h..h, jacobiField s ^ 2 * deriv (fun t => φ t / jacobiField t) s ^ 2 := by
    rw [key]
    exact integral_congr fun s hs => by simp only [hu s hs]
  refine ⟨key2, ?_⟩
  rw [key2]
  exact integral_nonneg hle fun s _ => by positivity

end RicciFlow.MeasureTheory.CatenoidStability
