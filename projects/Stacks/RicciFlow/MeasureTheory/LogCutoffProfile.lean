/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-! # The logarithmic cutoff behind the mass bound for the round wire

Source: the page `/geometric-measure-theory/currents.html` of the Differential Geometry Stacks
Project ("Currents, boundary and mass"), section `#wire` (boxed item `#minimum`, figure
`#spread-cutoff`) and section `#proof` (fold-outs `#wedge`, `#profile`, `#twice`,
`#linear-primitive`).

The page shows that every real two-current `T` in `ℝ³` whose boundary is the counterclockwise
unit circle `C` has mass at least `π`. It tests `T` against `d(χ_L η)` with `η = x dy` and a
cutoff `χ_L` that falls from one to zero as `log (r / 2)` runs from `0` to `L`. This file proves
the one-variable content of that argument. Currents, comass and the boundary formula are **not**
formalized here.

* The profile. `psi t = Real.smoothTransition (1 - t)`: it is one for `t ≤ 0`, zero for
  `t ≥ 1`, smooth, and takes values in `[0, 1]`. On `0 < t < 1` it equals the page's formula
  `e^{-1/(1-t)} / (e^{-1/t} + e^{-1/(1-t)}) = 1 / (1 + e^b)`, where `q = t (1 - t)` and
  `b = 1/(1-t) - 1/t = (2t - 1)/q`; here `b' = (1 - 2q)/q²` (`psi_eq_exp_div`,
  `psi_eq_one_div_one_add_exp`, `logit_eq`, `hasDerivAt_logit`). These are proved by
  unfolding Mathlib's `Real.smoothTransition` and `expNegInvGlue`.
* The sharp slope bound (`#profile`). On `0 < t < 1`,
  `psi' t = -(1 - 2q) / (4 q² cosh² (b/2))` (`hasDerivAt_psi`). Using `cosh² x ≥ 1 + x²` and
  `q b = 2t - 1`, the denominator is at least `4q² + 1 - 4q = (1 - 2q)²`; twice this minus
  `1 - 2q` is `(1 - 4q)(1 - 2q) ≥ 0` because `q ≤ 1/4`. Hence `|psi' t| ≤ 2` for every real
  `t` (`abs_deriv_psi_le_two`), with `psi' (1/2) = -2` (`deriv_psi_half`). So `A = 2` on the
  page, and it is sharp.
* The logarithmic cutoff (`#proof`). `chi L r = psi (log (r / 2) / L)`. For `L > 0` it is one
  on `0 ≤ r ≤ 2` (at `r = 0` because Lean's `Real.log 0 = 0`, matching the page's choice to set
  it to one at the origin) and zero for `r ≥ 2 e^L` (`chi_eq_one`, `chi_eq_zero`). For `r > 0`,
  `chi_L' r = psi' (log (r/2)/L) / (L r)` (`hasDerivAt_chi`), hence `r |chi_L' r| ≤ 2 / L`
  (`mul_abs_deriv_chi_le`), with equality at `r = 2 e^{L/2}` (`mul_abs_deriv_chi_peak`). At
  the widget value `L = 3` these give the peak `2/3` and the scalar bound
  `1 + r |chi_3' r| ≤ 1 + 2/3` (instantiated in the checks file); the comass bound for the
  two-form `d(chi_L η)` that the page derives from it is not proved here.
* Why a logarithm (`#wire`). For a plain rescaled profile `psi (r / R)` with `R > 0`, the
  weighted slope `r |d/dr psi (r/R)|` equals `u |psi' u|` at `u = r / R`
  (`mul_abs_deriv_rescaled`): enlarging `R` never makes it small.
* The wedge (`#wedge`). For reals `a, b, c, d`, `|a d - b c| ≤ √(a² + b²) √(c² + d²)`
  (`abs_mul_sub_mul_le`): the two-by-two determinant bound used for `(α ∧ β)(v, w)`. The
  reduction from forms and orthonormal pairs to this determinant is not proved here.
* The limit (`#proof`, `#twice`, `#linear-primitive`). If `x ≤ (1 + C/L) M` for every `L > 0`,
  then `x ≤ M` (`le_of_forall_le_one_add_div`; no sign condition on `C` or `M` is needed).
  Special cases: `π ≤ M` from `π ≤ (1 + 2/L) M` (`pi_le_of_forall_le`) and
  `|x| ≤ M` from `|x| ≤ (1 + C A / L) M` (`abs_le_of_forall_le_linear`). That the inequality
  `π ≤ (1 + 2/L) M(T)` holds for currents is the page's argument and is not proved here.

Mathlib's `Real.smoothTransition`, `expNegInvGlue` and the hyperbolic functions are used.
Ziyang Qin's `DifferentialGeometry` library has a derivative formula for `smoothTransition`,
`DifferentialGeometry.Topology.smoothTransition_hasDerivAt`
(file `Topology/Manifold/ChartDisk/Construction.lean`), and the one-sided, non-sharp bound
`deriv Real.smoothTransition x ≤ 40`,
`DifferentialGeometry.Topology.Morse.Attachment.Real.smoothTransition_deriv_le_forty`
(file `Topology/Morse/Attachment/ModelCell.lean`). This file does not import that library; it
proves the sharp two-sided bound `2` from Mathlib alone.
-/

namespace RicciFlow.MeasureTheory.LogCutoffProfile

open Real Filter Topology Set

/-- The cutoff profile of the page: `psi t = Real.smoothTransition (1 - t)`. It equals one for
`t ≤ 0`, zero for `t ≥ 1`, and on `0 < t < 1` it is
`e^{-1/(1-t)} / (e^{-1/t} + e^{-1/(1-t)})` (`psi_eq_exp_div`). -/
noncomputable def psi (t : ℝ) : ℝ := Real.smoothTransition (1 - t)

/-- The logarithmic cutoff `chi L r = psi (log (r / 2) / L)` of width `L` in the variable
`log r`. It is one for `0 ≤ r ≤ 2` and zero for `r ≥ 2 e^L` when `L > 0`. (Lean's conventions
`Real.log 0 = 0` and `x / 0 = 0` give it the value one at `r = 0` and for `L = 0`.) -/
noncomputable def chi (L r : ℝ) : ℝ := psi (Real.log (r / 2) / L)

/-- The profile is `C^n` for every finite `n`, since `Real.smoothTransition` is. -/
theorem psi_contDiff {n : ℕ∞} : ContDiff ℝ n psi :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The profile is differentiable everywhere. -/
theorem psi_differentiable : Differentiable ℝ psi :=
  (psi_contDiff (n := 1)).differentiable (by norm_num)

/-- The profile equals one on `t ≤ 0` (there `1 - t ≥ 1`). -/
theorem psi_eq_one_of_nonpos {t : ℝ} (ht : t ≤ 0) : psi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The profile equals zero on `t ≥ 1` (there `1 - t ≤ 0`). -/
theorem psi_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : psi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The profile takes values in `[0, 1]`. -/
theorem psi_mem_Icc (t : ℝ) : psi t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- On `x > 0`, Mathlib's glue function is `exp (-1 / x)`. -/
lemma expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) : expNegInvGlue x = Real.exp (-1 / x) := by
  rw [expNegInvGlue, neg_div, one_div]
  exact ite_eq_right_iff.2 fun h => absurd h (not_le.2 hx)

/-- The page's formula (`#profile`): for `0 < t < 1`,
`psi t = e^{-1/(1-t)} / (e^{-1/t} + e^{-1/(1-t)})`. Proved by unfolding
`Real.smoothTransition` and `expNegInvGlue`; `0 < t` and `t < 1` make both glue values
exponentials. -/
theorem psi_eq_exp_div {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    psi t =
      Real.exp (-1 / (1 - t)) / (Real.exp (-1 / t) + Real.exp (-1 / (1 - t))) := by
  rw [psi, Real.smoothTransition, sub_sub_cancel, expNegInvGlue_of_pos (by linarith),
    expNegInvGlue_of_pos ht0, add_comm]

/-- The logistic form (`#profile`): for `0 < t < 1`, `psi t = 1 / (1 + e^b)` with
`b = 1/(1-t) - 1/t`. -/
theorem psi_eq_one_div_one_add_exp {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    psi t = 1 / (1 + Real.exp (1 / (1 - t) - 1 / t)) := by
  rw [psi_eq_exp_div ht0 ht1]
  have hb : 1 / (1 - t) - 1 / t = -1 / t - -1 / (1 - t) := by ring
  rw [hb, Real.exp_sub]
  have ha := Real.exp_pos (-1 / (1 - t))
  have hc := Real.exp_pos (-1 / t)
  field_simp
  ring

/-- The exponent `b = 1/(1-t) - 1/t` equals `(2t - 1)/q` with `q = t (1 - t)`, for
`0 < t < 1`. -/
theorem logit_eq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 / (1 - t) - 1 / t = (2 * t - 1) / (t * (1 - t)) := by
  have h1 : (1 - t) ≠ 0 := by linarith
  field_simp
  ring

/-- The derivative of the exponent (`#profile`): `b' = (1 - 2q)/q²` with `q = t (1 - t)`,
for `0 < t < 1`. Indeed `b' = 1/(1-t)² + 1/t² = (t² + (1-t)²)/q²` and
`t² + (1 - t)² = 1 - 2q`. -/
theorem hasDerivAt_logit {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => 1 / (1 - s) - 1 / s)
      ((1 - 2 * (t * (1 - t))) / (t * (1 - t)) ^ 2) t := by
  have h1 : (1 - t) ≠ 0 := by linarith
  have hA : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
    ((hasDerivAt_id t).const_sub 1).inv (by simpa using h1)
  have hB : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0.ne'
  convert hA.sub hB using 1
  · funext s
    simp [one_div]
  · field_simp
    ring

/-- `e^b / (1 + e^b)² = 1 / (4 cosh² (b/2))`, the identity used on the page. -/
lemma exp_div_one_add_exp_sq (b : ℝ) :
    Real.exp b / (1 + Real.exp b) ^ 2 = 1 / (4 * Real.cosh (b / 2) ^ 2) := by
  have hy := Real.exp_pos (b / 2)
  have hb : Real.exp b = Real.exp (b / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [Real.cosh_eq, Real.exp_neg, hb]
  field_simp
  ring

/-- The derivative of the profile (`#profile`): for `0 < t < 1`, with `q = t (1 - t)` and
`b = 1/(1-t) - 1/t`,
`psi' t = -(1 - 2q) / (4 q² cosh² (b/2))`.
Near `t` the profile is `1/(1 + e^b)` (`psi_eq_one_div_one_add_exp`), whose derivative is
`-e^b b'/(1 + e^b)²`; then `hasDerivAt_logit` and `exp_div_one_add_exp_sq`. -/
theorem hasDerivAt_psi {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt psi
      (-(1 - 2 * (t * (1 - t))) /
        (4 * (t * (1 - t)) ^ 2 * Real.cosh ((1 / (1 - t) - 1 / t) / 2) ^ 2)) t := by
  set b : ℝ → ℝ := fun s => 1 / (1 - s) - 1 / s with hbdef
  have hb := hasDerivAt_logit ht0 ht1
  have hden : HasDerivAt (fun s => 1 + Real.exp (b s))
      (Real.exp (b t) * ((1 - 2 * (t * (1 - t))) / (t * (1 - t)) ^ 2)) t :=
    hb.exp.const_add 1
  have hpos : (1 + Real.exp (b t)) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  have hinv := hden.inv hpos
  have hev : psi =ᶠ[𝓝 t] fun s => (1 + Real.exp (b s))⁻¹ := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    rw [psi_eq_one_div_one_add_exp hs.1 hs.2, one_div]
  refine (hinv.congr_of_eventuallyEq hev).congr_deriv ?_
  have key := exp_div_one_add_exp_sq (b t)
  have hq : t * (1 - t) ≠ 0 := mul_ne_zero ht0.ne' (by linarith)
  have hc : Real.cosh (b t / 2) ≠ 0 := (Real.cosh_pos _).ne'
  calc -(Real.exp (b t) * ((1 - 2 * (t * (1 - t))) / (t * (1 - t)) ^ 2)) /
        (1 + Real.exp (b t)) ^ 2
      = -((1 - 2 * (t * (1 - t))) / (t * (1 - t)) ^ 2) *
          (Real.exp (b t) / (1 + Real.exp (b t)) ^ 2) := by ring
    _ = -(1 - 2 * (t * (1 - t))) /
          (4 * (t * (1 - t)) ^ 2 * Real.cosh ((1 / (1 - t) - 1 / t) / 2) ^ 2) := by
        rw [key, show (1 / (1 - t) - 1 / t) = b t from rfl]
        field_simp

/-- `cosh² x ≥ 1 + x²`, from `cosh² = 1 + sinh²` and `|sinh x| ≥ |x|`. -/
lemma one_add_sq_le_cosh_sq (x : ℝ) : 1 + x ^ 2 ≤ Real.cosh x ^ 2 := by
  have h1 : |x| ≤ |Real.sinh x| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg x)
  have h2 : x ^ 2 ≤ Real.sinh x ^ 2 := sq_le_sq.2 h1
  rw [Real.cosh_sq']
  linarith

/-- The slope bound inside `(0, 1)`: `|psi' t| ≤ 2`. With `q = t (1 - t) ≤ 1/4` and `q b = 2t - 1`,
`4 q² cosh² (b/2) ≥ 4 q² (1 + b²/4) = 4q² + 1 - 4q = (1 - 2q)²`, and
`2 (1 - 2q)² - (1 - 2q) = (1 - 4q)(1 - 2q) ≥ 0`. -/
lemma abs_deriv_psi_le_two_of_mem {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    |deriv psi t| ≤ 2 := by
  rw [(hasDerivAt_psi ht0 ht1).deriv]
  set q := t * (1 - t) with hqdef
  set b := 1 / (1 - t) - 1 / t with hbdef
  have hq : 0 < q := mul_pos ht0 (by linarith)
  have hq4 : q ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hqb : q * b = 2 * t - 1 := by
    have h1 : (1 - t) ≠ 0 := by linarith
    rw [hbdef, logit_eq ht0 ht1, hqdef]
    field_simp
  have hc := one_add_sq_le_cosh_sq (b / 2)
  have hD : (1 - 2 * q) ^ 2 ≤ 4 * q ^ 2 * Real.cosh (b / 2) ^ 2 := by
    have h4 : 0 ≤ 4 * q ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hc h4
    have hsq : 4 * q ^ 2 * (1 + (b / 2) ^ 2) = 4 * q ^ 2 + (q * b) ^ 2 := by ring
    rw [hsq, hqb] at this
    nlinarith
  have hDpos : 0 < 4 * q ^ 2 * Real.cosh (b / 2) ^ 2 := by
    have := Real.cosh_pos (b / 2)
    positivity
  rw [abs_div, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 - 2 * q), abs_of_pos hDpos,
    div_le_iff₀ hDpos]
  nlinarith

/-- `deriv psi` is continuous, since the profile is `C¹`. -/
lemma continuous_deriv_psi : Continuous (deriv psi) :=
  (psi_contDiff (n := 1)).continuous_deriv (by norm_num)

/-- The sharp slope bound (`#profile`): `|psi' t| ≤ 2` for every real `t`. Inside `(0, 1)` this
is `abs_deriv_psi_le_two_of_mem`; on `t < 0` and `t > 1` the profile is locally constant, so
`psi' t = 0`; at `t = 0` and `t = 1` the bound follows from continuity of `psi'`, using values
from the left of `0` and from the right of `1`. -/
theorem abs_deriv_psi_le_two (t : ℝ) : |deriv psi t| ≤ 2 := by
  have hlt : ∀ s : ℝ, s < 0 → deriv psi s = 0 := by
    intro s hs
    have hev : psi =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with u hu
      exact psi_eq_one_of_nonpos (le_of_lt hu)
    rw [hev.deriv_eq, deriv_const]
  have hgt : ∀ s : ℝ, 1 < s → deriv psi s = 0 := by
    intro s hs
    have hev : psi =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      exact psi_eq_zero_of_one_le (le_of_lt hu)
    rw [hev.deriv_eq, deriv_const]
  have hcont : Continuous fun s => |deriv psi s| := continuous_abs.comp continuous_deriv_psi
  rcases lt_trichotomy t 0 with h | h | h
  · rw [hlt t h, abs_zero]
    norm_num
  · subst h
    have hlim : Tendsto (fun s => |deriv psi s|) (𝓝[<] (0 : ℝ)) (𝓝 |deriv psi 0|) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hlt s hs, abs_zero]
    norm_num
  · rcases lt_trichotomy t 1 with h1 | h1 | h1
    · exact abs_deriv_psi_le_two_of_mem h h1
    · subst h1
      have hlim : Tendsto (fun s => |deriv psi s|) (𝓝[>] (1 : ℝ)) (𝓝 |deriv psi 1|) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hgt s hs, abs_zero]
      norm_num
    · rw [hgt t h1, abs_zero]
      norm_num

/-- Equality in the slope bound (`#profile`): `psi' (1/2) = -2`. At `t = 1/2`, `q = 1/4` and
`b = 0`, so `psi' = -(1/2)/(4 · (1/16) · 1) = -2`. -/
theorem deriv_psi_half : deriv psi (1 / 2) = -2 := by
  rw [(hasDerivAt_psi (by norm_num) (by norm_num)).deriv]
  norm_num

/-- The logarithmic cutoff is one on `0 ≤ r ≤ 2` when `L > 0`: there `log (r/2) ≤ 0`
(with `Real.log 0 = 0` at `r = 0`), so the argument of `psi` is `≤ 0`. -/
theorem chi_eq_one {L r : ℝ} (hL : 0 < L) (hr0 : 0 ≤ r) (hr2 : r ≤ 2) : chi L r = 1 := by
  apply psi_eq_one_of_nonpos
  have hlog : Real.log (r / 2) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
  exact div_nonpos_of_nonpos_of_nonneg hlog hL.le

/-- The logarithmic cutoff vanishes on `r ≥ 2 e^L` when `L > 0`: there `log (r/2) ≥ L`, so the
argument of `psi` is `≥ 1`. -/
theorem chi_eq_zero {L r : ℝ} (hL : 0 < L) (hr : 2 * Real.exp L ≤ r) : chi L r = 0 := by
  apply psi_eq_zero_of_one_le
  have hr2 : 0 < r / 2 := by
    have := Real.exp_pos L
    linarith
  have hlog : L ≤ Real.log (r / 2) := (Real.le_log_iff_exp_le hr2).2 (by linarith)
  rw [le_div_iff₀ hL]
  linarith

/-- The logarithmic cutoff takes values in `[0, 1]`. -/
theorem chi_mem_Icc (L r : ℝ) : chi L r ∈ Set.Icc (0 : ℝ) 1 := psi_mem_Icc _

/-- The chain rule for the logarithmic cutoff (`#proof`): for `r > 0`,
`d/dr chi L r = psi' (log (r/2) / L) / (L r)`, since `d/dr log (r/2) = 1/r`. (No sign
condition on `L` is needed: for `L = 0` both sides are zero by Lean's `x / 0 = 0`.) -/
theorem hasDerivAt_chi {L r : ℝ} (hr : 0 < r) :
    HasDerivAt (chi L) (deriv psi (Real.log (r / 2) / L) / (L * r)) r := by
  have hlog : HasDerivAt (fun s : ℝ => Real.log (s / 2) / L) (1 / 2 / (r / 2) / L) r :=
    (((hasDerivAt_id r).div_const 2).log (by simp [hr.ne'])).div_const L
  have h := (psi_differentiable _).hasDerivAt.comp r hlog
  rw [show chi L = psi ∘ fun s : ℝ => Real.log (s / 2) / L from rfl]
  convert h using 1
  rcases eq_or_ne L 0 with hL | hL
  · subst hL
    simp
  · field_simp

/-- The weighted slope bound (`#proof`): for `L > 0` and `r > 0`,
`r |chi_L' r| ≤ 2 / L`. By `hasDerivAt_chi`, `r |chi_L' r| = |psi' u| / L` with
`u = log (r/2)/L`, and `|psi' u| ≤ 2` (`abs_deriv_psi_le_two`). -/
theorem mul_abs_deriv_chi_le {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    r * |deriv (chi L) r| ≤ 2 / L := by
  rw [(hasDerivAt_chi hr).deriv, abs_div, abs_of_pos (mul_pos hL hr)]
  have : r * (|deriv psi (Real.log (r / 2) / L)| / (L * r)) =
      |deriv psi (Real.log (r / 2) / L)| / L := by
    field_simp
  rw [this]
  gcongr
  exact abs_deriv_psi_le_two _

/-- The peak of the weighted slope (`#spread-cutoff`): for `L > 0`, at `r = 2 e^{L/2}` (the
midpoint `u = 1/2` in the logarithmic variable) `r |chi_L' r| = 2 / L`, so the bound
`mul_abs_deriv_chi_le` is attained. -/
theorem mul_abs_deriv_chi_peak {L : ℝ} (hL : 0 < L) :
    2 * Real.exp (L / 2) *
        |deriv (chi L) (2 * Real.exp (L / 2))| = 2 / L := by
  have hr : 0 < 2 * Real.exp (L / 2) := by positivity
  rw [(hasDerivAt_chi hr).deriv]
  have hu : Real.log (2 * Real.exp (L / 2) / 2) / L = 1 / 2 := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.log_exp]
    field_simp
  rw [hu, deriv_psi_half, abs_div, abs_neg, abs_of_pos (mul_pos hL hr)]
  field_simp
  norm_num

/-- Why a logarithm (`#wire`): for `R > 0`, the rescaled profile `s ↦ psi (s / R)` has weighted
slope `r |d/dr psi (r/R)| = (r/R) |psi' (r/R)|`, a function of `u = r/R` alone; enlarging `R`
moves the transition outward without lowering its maximum. -/
theorem mul_abs_deriv_rescaled {R : ℝ} (hR : 0 < R) (r : ℝ) :
    r * |deriv (fun s : ℝ => psi (s / R)) r| =
      r / R * |deriv psi (r / R)| := by
  have h := (psi_differentiable (r / R)).hasDerivAt.comp r ((hasDerivAt_id r).div_const R)
  rw [show (fun s : ℝ => psi (s / R)) = psi ∘ fun s => id s / R from rfl, h.deriv, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / R)]
  ring

/-- The two-by-two determinant bound (`#wedge`): `|a d - b c| ≤ √(a² + b²) √(c² + d²)`, from
Lagrange's identity `(a² + b²)(c² + d²) = (a d - b c)² + (a c + b d)²`. -/
theorem abs_mul_sub_mul_le (a b c d : ℝ) :
    |a * d - b * c| ≤ Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (a * c + b * d)]

/-- The limit `L → ∞` (`#proof`): if `x ≤ (1 + C/L) M` for every `L > 0`, then `x ≤ M`. The
right side tends to `M`; no sign condition on `C` or `M` is needed. -/
theorem le_of_forall_le_one_add_div {x C M : ℝ}
    (h : ∀ L : ℝ, 0 < L → x ≤ (1 + C / L) * M) : x ≤ M := by
  have ht : Tendsto (fun L : ℝ => (1 + C / L) * M) atTop (𝓝 ((1 + 0) * M)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).const_add 1).mul_const M
  rw [add_zero, one_mul] at ht
  exact ge_of_tendsto ht ((eventually_gt_atTop 0).mono fun L hL => h L hL)

/-- The scalar last step of `#minimum` with `A = 2`: if `π ≤ (1 + 2/L) M` for every `L > 0`,
then `π ≤ M`. (For a current `T` with boundary the unit circle, the page proves the hypothesis
with `M = M(T)`; that part is not proved here.) -/
theorem pi_le_of_forall_le {M : ℝ} (h : ∀ L : ℝ, 0 < L → Real.pi ≤ (1 + 2 / L) * M) :
    Real.pi ≤ M :=
  le_of_forall_le_one_add_div h

/-- The scalar last step of `#linear-primitive`: if `|x| ≤ (1 + C A / L) M` for every `L > 0`,
then `|x| ≤ M`. -/
theorem abs_le_of_forall_le_linear {x C A M : ℝ}
    (h : ∀ L : ℝ, 0 < L → |x| ≤ (1 + C * A / L) * M) : |x| ≤ M :=
  le_of_forall_le_one_add_div h

end RicciFlow.MeasureTheory.LogCutoffProfile
