/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Complex.Wirtinger
import RicciFlow.Analysis.RadialLaplacian

/-! # The complex Hessian of a radial potential on `ℂ`

For `z ∈ ℂ` write `s = |z|²`. Let `f : ℝ → ℝ` be a function of one real variable and consider
the radial potential `u(z) = f(|z|²)`. The coefficient of `i ∂∂̄ u` with respect to
`i dz ∧ dz̄` is the mixed Wirtinger derivative `∂²u/∂z∂z̄` (`dz (dzbar u)`), and

  `∂²/∂z∂z̄ f(|z|²) = f′(s) + s f″(s)`   (`dz_dzbar_radial`).

The only hypothesis is that `f` is `C²` at the single value `s = |z|²`; there is no division by
`|z|`, so the formula holds at `z = 0` too. The mixed derivative is not the one-variable second
derivative: for `f(s) = s²` it is `4s`, not `f″ = 2`.

Instances (all on the whole plane unless stated):

* Fubini–Study family, `f(s) = log(1 + a² s)`: coefficient `a² / (1 + a² s)²`; it is `a²` at
  `z = 0`, and `a = 1` is the Fubini–Study potential with coefficient `1 / (1 + s)²`
  (`dz_dzbar_log_one_add_mul`).
* Height function `h(s) = (1 − s)/(1 + s)`: coefficient `(2s − 2)/(1 + s)³`, which is `−2` at
  `z = 0` (`dz_dzbar_height`). Hence the potential `log(1 + s) + ε h(s)` of
  `ω_FS + ε i∂∂̄ h` has coefficient `1 − 2ε` at `z = 0`, which is `≤ 0` once `ε ≥ 1/2`
  (`dz_dzbar_log_add_smul_height_zero`): a form in the same class as `ω_FS` need not be
  positive.
* `log |z|²` has zero mixed derivative at every `z ≠ 0` (`dz_dzbar_log_norm_sq`): it is
  harmonic off the origin, and the hypothesis "`f` is `C²` at `s`" fails for `log` at `s = 0`.
* Pole chart. For `a ≠ 0` the function `u = log((1 + a² s)/(1 + s))` satisfies
  `u(1/w) = log((|w|² + a²)/(|w|² + 1))` for `w ≠ 0` (`log_ratio_inv`); the right side is smooth
  across `w = 0`, and its coefficient is `a²/(|w|² + a²)² − 1/(|w|² + 1)²`
  (`dz_dzbar_pole_chart`), which is `a⁻² − 1` at `w = 0`.

The geometric reading, not proved here: `ω_FS + i ∂∂̄ u` is the metric with potential
`log(1 + a² |z|²)` in the chart at `0`; in the chart at the pole its potential differs from
`log(|w|² + a²)` by a pluriharmonic term, so its density there is `a⁻²` while it is `a²` at
`z = 0`. This is the "fixed class, changed density" example of the page.

Source: Differential Geometry Stacks Project, complex geometry, *Kähler geometry*, the Kähler cone
(`/threetheorems/complex-geometry/kahler-geometry/kahler-cone.html#sphere-density-dilation` and
`#positivity-in-one-class-answer`).

Proof. Write `q(z) = |z|²`. On `ℂ = ℝ²`, `Δq = 4` (`laplacian_norm_sq` with `dim_ℝ ℂ = 2`) and
`|∇q|² = |2z|² = 4s`. The chain rule for the Laplacian (`laplacian_comp`) gives
`Δ(f ∘ q) = f′(s) Δq + f″(s) |∇q|² = 4 f′(s) + 4 s f″(s)`, and `Δ = 4 ∂²/∂z∂z̄`
(`laplacian_real_eq_four_mul_dz_dzbar`) divides this by `4`.
-/

open Filter Topology Laplacian

namespace RicciFlow.Complex.RadialPotential

open RicciFlow.Complex.Wirtinger

/-- The gradient of `q(z) = |z|²` on `ℂ = ℝ²` is `2z`, so `|∇q(z)|² = 4 |z|²`. -/
theorem norm_gradient_norm_sq_sq (z : ℂ) :
    ‖gradient (fun w : ℂ => ‖w‖ ^ 2) z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
  rw [RicciFlow.Analysis.RadialLaplacian.norm_gradient_eq_norm_fderiv, fderiv_norm_sq_apply,
    ← ofNat_smul_eq_nsmul (R := ℝ), norm_smul, innerSL_apply_norm, Real.norm_two]
  ring

/-- **Complex Hessian of a radial potential.** Let `s = |z|²` and let `f : ℝ → ℝ` be `C²` at
`s`. Then the coefficient of `i ∂∂̄ f(|z|²)` is
`∂²/∂z∂z̄ f(|z|²) = f′(s) + s f″(s)`, with `f′ = deriv f` and `f″ = deriv (deriv f)`.

The `C²` hypothesis is used twice: in the Laplacian chain rule
`Δ(f ∘ q) = f′(q) Δq + f″(q) |∇q|²` for `q = |·|²` (with `Δq = 4`, `|∇q|² = 4s`), and in
`Δ = 4 ∂²/∂z∂z̄`, which needs `f ∘ q` to be `C²` at `z`. No division by `|z|` occurs, so `z = 0`
is allowed. -/
theorem dz_dzbar_radial {f : ℝ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f (‖z‖ ^ 2)) :
    dz (dzbar fun w => ((f (‖w‖ ^ 2) : ℝ) : ℂ)) z =
      ((deriv f (‖z‖ ^ 2) + ‖z‖ ^ 2 * deriv (deriv f) (‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hq : ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hu : ContDiffAt ℝ 2 (fun w : ℂ => f (‖w‖ ^ 2)) z :=
    ContDiffAt.comp (g := f) (f := fun w : ℂ => ‖w‖ ^ 2) z hf hq
  have hΔ : ((Δ (fun w : ℂ => f (‖w‖ ^ 2)) z : ℝ) : ℂ) =
      4 * dz (dzbar fun w => ((f (‖w‖ ^ 2) : ℝ) : ℂ)) z :=
    laplacian_real_eq_four_mul_dz_dzbar hu
  have hc : Δ (fun w : ℂ => f (‖w‖ ^ 2)) z =
      deriv f (‖z‖ ^ 2) * Δ (fun w : ℂ => ‖w‖ ^ 2) z +
        deriv (deriv f) (‖z‖ ^ 2) * ‖gradient (fun w : ℂ => ‖w‖ ^ 2) z‖ ^ 2 :=
    RicciFlow.Analysis.LaplacianRules.laplacian_comp hf hq
  rw [RicciFlow.Analysis.RadialLaplacian.laplacian_norm_sq, norm_gradient_norm_sq_sq,
    Complex.finrank_real_complex] at hc
  have h4 : dz (dzbar fun w => ((f (‖w‖ ^ 2) : ℝ) : ℂ)) z =
      ((Δ (fun w : ℂ => f (‖w‖ ^ 2)) z / 4 : ℝ) : ℂ) := by
    push_cast
    rw [hΔ]
    ring
  rw [h4, hc]
  congr 1
  push_cast
  ring

/-- The radial formula with the derivatives supplied explicitly. Let `s = |z|²` (given as the
equation `hs`). If `f` is `C²` at `s`, has derivative `f′(t)` at every `t` near `s`, and `f′`
has derivative `f″` at `s`, then `∂²/∂z∂z̄ f(|z|²) = f′(s) + s f″`. The neighbourhood
hypothesis identifies `deriv f` with `f′` near `s`, hence `deriv (deriv f) s = f″`. -/
theorem dz_dzbar_radial_of_hasDerivAt {f f' : ℝ → ℝ} {f'' s : ℝ} {z : ℂ} (hs : ‖z‖ ^ 2 = s)
    (hf : ContDiffAt ℝ 2 f s) (hf' : ∀ᶠ t in 𝓝 s, HasDerivAt f (f' t) t)
    (hf'' : HasDerivAt f' f'' s) :
    dz (dzbar fun w => ((f (‖w‖ ^ 2) : ℝ) : ℂ)) z = ((f' s + s * f'' : ℝ) : ℂ) := by
  subst hs
  have hd : deriv f =ᶠ[𝓝 (‖z‖ ^ 2)] f' := hf'.mono fun t ht => ht.deriv
  rw [dz_dzbar_radial hf, hd.deriv_eq, hd.eq_of_nhds, hf''.deriv]

/-- Near a point where `c + b s > 0`, the affine function stays positive. -/
private lemma eventually_pos_affine {b c s : ℝ} (h : 0 < c + b * s) :
    ∀ᶠ t in 𝓝 s, 0 < c + b * t := by
  have hc : Continuous fun t : ℝ => c + b * t := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds h)

/-- `d/dt log(c + b t) = b / (c + b t)` where `c + b t ≠ 0`. -/
private lemma hasDerivAt_log_affine {b c t : ℝ} (h : c + b * t ≠ 0) :
    HasDerivAt (fun t => Real.log (c + b * t)) (b / (c + b * t)) t := by
  have := (((hasDerivAt_id' (x := t)).const_mul b).const_add c).log (by simpa using h)
  simpa using this

/-- `d/dt (d / (c + b t)) = −d b / (c + b t)²` where `c + b t ≠ 0`. -/
private lemma hasDerivAt_div_affine {b c d t : ℝ} (h : c + b * t ≠ 0) :
    HasDerivAt (fun t => d / (c + b * t)) (-(d * b) / (c + b * t) ^ 2) t := by
  have := (hasDerivAt_const t d).div (((hasDerivAt_id' (x := t)).const_mul b).const_add c) h
  exact this.congr_deriv (by ring)

/-- `log(c + b t)` is `C²` where `c + b t ≠ 0`. -/
private lemma contDiffAt_log_affine {b c t : ℝ} (h : c + b * t ≠ 0) :
    ContDiffAt ℝ 2 (fun t => Real.log (c + b * t)) t :=
  (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).log h

/-- **The Fubini–Study family.** For every real `a`, the potential `log(1 + a² |z|²)` has
`∂²/∂z∂z̄ log(1 + a² |z|²) = a² / (1 + a² |z|²)²`. Here `f(s) = log(1 + a² s)`,
`f′ = a²/(1 + a² s)`, `f″ = −a⁴/(1 + a² s)²`, and `f′ + s f″ = a²/(1 + a² s)²`; the hypothesis
`1 + a² s > 0` holds for every `s ≥ 0`. At `z = 0` the coefficient is `a²`; for `a = 1` this is
the Fubini–Study coefficient `1/(1 + |z|²)²`. -/
theorem dz_dzbar_log_one_add_mul (a : ℝ) (z : ℂ) :
    dz (dzbar fun w => ((Real.log (1 + a ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ)) z =
      ((a ^ 2 / (1 + a ^ 2 * ‖z‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hs : 0 < 1 + a ^ 2 * ‖z‖ ^ 2 := by positivity
  rw [dz_dzbar_radial_of_hasDerivAt (f' := fun t => a ^ 2 / (1 + a ^ 2 * t)) rfl
    (contDiffAt_log_affine hs.ne')
    ((eventually_pos_affine hs).mono fun t ht => hasDerivAt_log_affine ht.ne')
    (hasDerivAt_div_affine hs.ne')]
  congr 1
  field_simp
  ring

/-- `h(t) = (1 − t)/(1 + t)` has derivative `−2/(1 + t)²`, written `−2/((1 + t)(1 + t))`. -/
private lemma hasDerivAt_height {t : ℝ} (h : 1 + t ≠ 0) :
    HasDerivAt (fun t => (1 - t) / (1 + t)) (-2 / ((1 + t) * (1 + t))) t := by
  have := ((hasDerivAt_id' (x := t)).const_sub 1).div ((hasDerivAt_id' (x := t)).const_add 1) h
  exact this.congr_deriv (by field_simp; ring)

/-- `t ↦ −2/((1 + t)(1 + t))` has derivative `4/(1 + t)³`. -/
private lemma hasDerivAt_height_deriv {t : ℝ} (h : 1 + t ≠ 0) :
    HasDerivAt (fun t => -2 / ((1 + t) * (1 + t))) (4 / (1 + t) ^ 3) t := by
  have h1 := (hasDerivAt_id' (x := t)).const_add 1
  have := (hasDerivAt_const t (-2 : ℝ)).div (h1.mul h1) (mul_ne_zero h h)
  exact this.congr_deriv (by simp only [Pi.mul_apply]; field_simp; ring)

/-- The height function `(1 − t)/(1 + t)` is `C²` where `1 + t ≠ 0`. -/
private lemma contDiffAt_height {t : ℝ} (h : 1 + t ≠ 0) :
    ContDiffAt ℝ 2 (fun t => (1 - t) / (1 + t)) t :=
  (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) h

/-- **The height function.** For `h(s) = (1 − s)/(1 + s)` (the height coordinate of the unit
sphere under inverse stereographic projection from the south pole, in `s = |z|²`),
`∂²/∂z∂z̄ h(|z|²) = (2|z|² − 2)/(1 + |z|²)³`. Here `h′ = −2/(1 + s)²`, `h″ = 4/(1 + s)³`, and
`h′ + s h″ = (2s − 2)/(1 + s)³`; `1 + s > 0` makes `h` smooth. The value at `z = 0` is `−2`. -/
theorem dz_dzbar_height (z : ℂ) :
    dz (dzbar fun w => (((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2) : ℝ) : ℂ)) z =
      (((2 * ‖z‖ ^ 2 - 2) / (1 + ‖z‖ ^ 2) ^ 3 : ℝ) : ℂ) := by
  have hs : 0 < 1 + 1 * ‖z‖ ^ 2 := by positivity
  have hs' : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [dz_dzbar_radial_of_hasDerivAt (f' := fun t => -2 / ((1 + t) * (1 + t))) rfl
    (contDiffAt_height hs')
    ((eventually_pos_affine hs).mono fun t ht => hasDerivAt_height (by linarith))
    (hasDerivAt_height_deriv hs')]
  congr 1
  field_simp
  ring

/-- **Positivity is not a property of the class.** For every real `ε`, the potential
`log(1 + |z|²) + ε (1 − |z|²)/(1 + |z|²)` of `ω_FS + ε i∂∂̄ h` has
`∂²/∂z∂z̄ = 1 − 2ε` at `z = 0`: the Fubini–Study term contributes `1` and the height term `−2ε`
(`dz_dzbar_log_one_add_mul`, `dz_dzbar_height`). So the coefficient is `≤ 0` at `z = 0` once
`ε ≥ 1/2`. At `s = 0` the term `s f″(s)` vanishes, so only `f′(0) = 1 − 2ε` is computed. -/
theorem dz_dzbar_log_add_smul_height_zero (ε : ℝ) :
    dz (dzbar fun w =>
        ((Real.log (1 + ‖w‖ ^ 2) + ε * ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) : ℝ) : ℂ)) 0 =
      ((1 - 2 * ε : ℝ) : ℂ) := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 1 + t ≠ 0 :=
    (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)).mono fun t ht => by linarith
  have hD : ∀ {t : ℝ}, 1 + t ≠ 0 → HasDerivAt
      (fun t => Real.log (1 + t) + ε * ((1 - t) / (1 + t)))
      (1 / (1 + t) + ε * (-2 / ((1 + t) * (1 + t)))) t := fun h =>
    (((hasDerivAt_id' (x := _)).const_add 1).log h).add ((hasDerivAt_height h).const_mul ε)
  have hDD := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).div
    ((hasDerivAt_id' (x := (0 : ℝ))).const_add 1) (by norm_num)).add
    ((hasDerivAt_height_deriv (t := 0) (by norm_num)).const_mul ε)
  have hC : ContDiffAt ℝ 2 (fun t => Real.log (1 + t) + ε * ((1 - t) / (1 + t))) 0 :=
    ((contDiffAt_const.add contDiffAt_id).log (by norm_num)).add
      (contDiffAt_const.mul (contDiffAt_height (by norm_num)))
  rw [dz_dzbar_radial_of_hasDerivAt (by simp) hC (hev.mono fun t ht => hD ht) hDD]
  congr 1
  norm_num
  ring

/-- **`log |z|²` is harmonic off the origin.** For `z ≠ 0`, `∂²/∂z∂z̄ log |z|² = 0`. Here
`f = log`, `f′(s) = 1/s`, `f″(s) = −1/s²`, so `f′ + s f″ = 0`; the hypothesis `z ≠ 0` makes
`s > 0`, where `log` is smooth. At `z = 0` the radial formula does not apply (`log` is not `C²`
at `0`); in the sense of currents `i∂∂̄ log |z|²` is a multiple of the point mass at `0`
(not proved here). -/
theorem dz_dzbar_log_norm_sq {z : ℂ} (hz : z ≠ 0) :
    dz (dzbar fun w => ((Real.log (‖w‖ ^ 2) : ℝ) : ℂ)) z = 0 := by
  have hs : ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [dz_dzbar_radial_of_hasDerivAt (f' := fun t => t⁻¹) rfl
    (Real.contDiffAt_log.2 hs)
    ((eventually_ne_nhds hs).mono fun t ht => Real.hasDerivAt_log ht)
    (hasDerivAt_inv hs)]
  push_cast
  field_simp
  ring

/-- **The pole chart.** For `a ≠ 0`, the function `log((|w|² + a²)/(|w|² + 1))` (which is
`u(1/w)` for `u = log((1 + a² s)/(1 + s))`, see `log_ratio_inv`) has
`∂²/∂w∂w̄ = a²/(|w|² + a²)² − 1/(|w|² + 1)²` at every `w`, including `w = 0`, where it is
`a⁻² − 1`. Here `f(t) = log((t + a²)/(t + 1))`, `f′ = 1/(t + a²) − 1/(t + 1)`,
`f″ = −1/(t + a²)² + 1/(t + 1)²`; the hypothesis `a ≠ 0` gives `t + a² > 0` near every
`t ≥ 0`, so `f` is smooth there. -/
theorem dz_dzbar_pole_chart {a : ℝ} (ha : a ≠ 0) (w : ℂ) :
    dz (dzbar fun v => ((Real.log ((‖v‖ ^ 2 + a ^ 2) / (‖v‖ ^ 2 + 1)) : ℝ) : ℂ)) w =
      ((a ^ 2 / (‖w‖ ^ 2 + a ^ 2) ^ 2 - 1 / (‖w‖ ^ 2 + 1) ^ 2 : ℝ) : ℂ) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hsa : 0 < ‖w‖ ^ 2 + a ^ 2 := by positivity
  have hs1 : 0 < ‖w‖ ^ 2 + 1 := by positivity
  have hD : ∀ {t : ℝ}, 0 < t + a ^ 2 → 0 < t + 1 → HasDerivAt
      (fun t => Real.log ((t + a ^ 2) / (t + 1))) (1 / (t + a ^ 2) - 1 / (t + 1)) t := by
    intro t h1 h2
    have hq := ((hasDerivAt_id' (x := t)).add_const (a ^ 2)).div
      ((hasDerivAt_id' (x := t)).add_const 1) h2.ne'
    have h1' := h1.ne'
    have h2' := h2.ne'
    exact (hq.log (div_ne_zero h1' h2')).congr_deriv
      (by simp only [Pi.div_apply]; field_simp)
  have hDD := ((hasDerivAt_const (‖w‖ ^ 2) (1 : ℝ)).div
    ((hasDerivAt_id' (x := ‖w‖ ^ 2)).add_const (a ^ 2)) hsa.ne').sub
    ((hasDerivAt_const (‖w‖ ^ 2) (1 : ℝ)).div
      ((hasDerivAt_id' (x := ‖w‖ ^ 2)).add_const 1) hs1.ne')
  have hC : ContDiffAt ℝ 2 (fun t => Real.log ((t + a ^ 2) / (t + 1))) (‖w‖ ^ 2) :=
    ((contDiffAt_id.add contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
      hs1.ne').log (div_ne_zero hsa.ne' hs1.ne')
  have hev1 : ∀ᶠ t in 𝓝 (‖w‖ ^ 2), 0 < t + a ^ 2 :=
    (eventually_pos_affine (b := 1) (c := a ^ 2) (by linarith)).mono fun t ht => by linarith
  have hev2 : ∀ᶠ t in 𝓝 (‖w‖ ^ 2), 0 < t + 1 :=
    (eventually_pos_affine (b := 1) (c := 1) (by linarith)).mono fun t ht => by linarith
  rw [dz_dzbar_radial_of_hasDerivAt rfl hC
    ((hev1.and hev2).mono fun t ht => hD ht.1 ht.2) hDD]
  congr 1
  field_simp
  ring

/-- **Change to the pole chart.** For `w ≠ 0` and every real `a`, writing `z = 1/w`,
`log((1 + a² |z|²)/(1 + |z|²)) = log((|w|² + a²)/(|w|² + 1))`: multiply numerator and
denominator by `|w|²`, which is nonzero because `w ≠ 0`. -/
theorem log_ratio_inv (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    Real.log ((1 + a ^ 2 * ‖w⁻¹‖ ^ 2) / (1 + ‖w⁻¹‖ ^ 2)) =
      Real.log ((‖w‖ ^ 2 + a ^ 2) / (‖w‖ ^ 2 + 1)) := by
  have hr : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [norm_inv]
  congr 1
  field_simp

end RicciFlow.Complex.RadialPotential
