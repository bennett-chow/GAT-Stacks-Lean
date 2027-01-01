/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The Hopf metric: dilation invariance and the closedness defect

Source: *A compact Hermitian surface that admits no Kähler metric*, DG Stacks,
`complex-geometry/kahler-geometry/hopf-surface.html`, sections `#quotient`, `#metric`
and `#radial-loop-answer`.

The Hopf surface `H` is the quotient of `ℂ² \ {0}` by the dilation `F(z) = 2z`. We work
upstairs, on `ℝ⁴ = ℂ²`, written as `EuclideanSpace ℝ (Fin 4)` with real coordinates
`(x¹, y¹, x², y²)` at indices `0, 1, 2, 3`, so `z₁ = x¹ + i y¹` and `z₂ = x² + i y²`.

* `omega0` is the Euclidean Kähler form `ω₀ = dx¹ ∧ dy¹ + dx² ∧ dy²`, with the convention
  `(dx ∧ dy)(u, v) = u_x v_y - u_y v_x`.
* `gH z` and `omegaH z` are the Hopf metric `g_H = |z|⁻² g₀` and its form `ω_H = |z|⁻² ω₀` at
  the point `z`.
* `wedge3 θ ω` is the three-form `θ ∧ ω` of a one-form `θ` and a two-form `ω`, normalized by
  `(θ ∧ ω)(u, v, w) = θ(u) ω(v, w) - θ(v) ω(u, w) + θ(w) ω(u, v)`; for instance
  `(dx¹ ∧ dx² ∧ dy²)(e₀, e₂, e₃) = 1`.

What is proved.

* Polar description (`#quotient`): for `z ≠ 0`, with `t = log₂ |z|` and `q = z / |z|`, one has
  `|q| = 1` and `z = 2^t q`; the pair `(t, q)` with `|q| = 1` is unique; and the dilation sends
  `2^t q` to `2^(t+1) q`.
* Invariance (`#metric`): `g_H(2z)(2u, 2v) = g_H(z)(u, v)` and the same for `ω_H`, that is
  `F^* g_H = g_H` and `F^* ω_H = ω_H`, pointwise.
* Closedness defect (`#metric`): for `z ≠ 0` the derivatives of `log |x|²` and `|x|⁻²` at `z`
  are `L = (2/|z|²) ⟨z, ·⟩` and `-|z|⁻² L`. Taking `dω_H = d(|z|⁻²) ∧ ω₀` as the definition
  (the page's input `dω₀ = 0` is not formalized here), this equals `-d log |z|² ∧ ω_H` at every
  `z ≠ 0`, and at `z = (1, 0)` one has `d log |z|² = 2 dx¹` and
  `(dω_H)(e₀, e₂, e₃) = -2 ≠ 0`.
* Injectivity (`#radial-loop-answer`): if `θ ∧ ω₀ = 0` then `θ = 0`, because
  `(θ ∧ ω₀)` evaluated on `(e₀, e₂, e₃)`, `(e₁, e₂, e₃)`, `(e₀, e₁, e₂)`, `(e₀, e₁, e₃)` gives
  `θ(e₀), θ(e₁), θ(e₂), θ(e₃)`. The same holds for `c ω₀` with `c ≠ 0`, hence for `ω_H` at
  each `z ≠ 0`.
* Loop (`#radial-loop-answer`): along `t ↦ 2^t q` with `|q| = 1`, `log |2^t q|² = 2 t log 2`,
  so `-(log |z(1)|² - log |z(0)|²) = -2 log 2 ≠ 0`; and `log |2z|² = log |z|² + 2 log 2` for
  `z ≠ 0`. The integral `∫ ϑ` of `ϑ = -d log |z|²` along the path equals this difference by the
  fundamental theorem of calculus; that line-integral identity, the descent of `ϑ` to `H`, the
  smooth structure of `H`, and the Stokes and Betti-number arguments are not proved here.
-/

namespace RicciFlow.Complex.HopfSurfaceClosedness

noncomputable section

/-- The Euclidean Kähler form `ω₀ = dx¹ ∧ dy¹ + dx² ∧ dy²` on `ℂ² = ℝ⁴`, in real coordinates
`(x¹, y¹, x², y²)` at indices `0, 1, 2, 3`, with `(dx ∧ dy)(u, v) = u_x v_y - u_y v_x`. -/
def omega0 (u v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2

/-- The Hopf metric `g_H = |z|⁻² g₀` at the point `z`, evaluated on tangent vectors `u, v`.
Here `g₀` is the Euclidean inner product. It is positive definite only for `z ≠ 0`; at `z = 0`
Lean's convention `0⁻¹ = 0` gives the zero form. -/
def gH (z u v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (‖z‖ ^ 2)⁻¹ * inner ℝ u v

/-- The form `ω_H = |z|⁻² ω₀` of the Hopf metric at the point `z`, a positive multiple of
`omega0` when `z ≠ 0`. -/
def omegaH (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ :=
  (‖z‖ ^ 2)⁻¹ • omega0

/-- The three-form `θ ∧ ω` of a one-form `θ` and a two-form `ω` on `ℝ⁴`, normalized by
`(θ ∧ ω)(u, v, w) = θ(u) ω(v, w) - θ(v) ω(u, w) + θ(w) ω(u, v)`. With this normalization
`(dx¹ ∧ dx² ∧ dy²)(e₀, e₂, e₃) = 1`. -/
def wedge3 (θ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (ω : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
    (u v w : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  θ u * ω v w - θ v * ω u w + θ w * ω u v

/-- Polar description (`#quotient`). For `z ≠ 0` put `t = log₂ |z|` and `q = |z|⁻¹ z`. Then
`q` lies on the unit sphere and `z = 2^t q`. The hypothesis `z ≠ 0` makes `|z| > 0`, which is
used for `|q| = 1` and for `2^(log₂ |z|) = |z|`. -/
theorem polar_decomposition {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0) :
    ‖‖z‖⁻¹ • z‖ = 1 ∧ (2 : ℝ) ^ Real.logb 2 ‖z‖ • (‖z‖⁻¹ • z) = z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [Real.rpow_logb (by norm_num) (by norm_num) hn, smul_smul, mul_inv_cancel₀ hn.ne',
      one_smul]

/-- Uniqueness of the polar description (`#quotient`): if `2^t q = 2^s p` with `|q| = |p| = 1`,
then `t = s` and `q = p`. Taking norms gives `2^t = 2^s`, hence `t = s`; cancelling the
positive scalar `2^t` gives `q = p`. -/
theorem polar_unique {q p : EuclideanSpace ℝ (Fin 4)} {t s : ℝ} (hq : ‖q‖ = 1) (hp : ‖p‖ = 1)
    (h : (2 : ℝ) ^ t • q = (2 : ℝ) ^ s • p) : t = s ∧ q = p := by
  have h2 : ‖(2 : ℝ) ^ t • q‖ = ‖(2 : ℝ) ^ s • p‖ := by rw [h]
  rw [norm_smul, norm_smul, hq, hp, mul_one, mul_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h2
  have hts : t = s := by
    have h3 := congrArg (Real.logb 2) h2
    rwa [Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at h3
  subst hts
  exact ⟨rfl, smul_right_injective _ (by positivity : (2 : ℝ) ^ t ≠ 0) h⟩

/-- The dilation `F(z) = 2z` shifts the radial coordinate: `2 · (2^t q) = 2^(t+1) q`, and `q`
is unchanged (`#quotient`). No hypothesis is needed. -/
theorem dilation_shifts_exponent (q : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
    (2 : ℝ) • ((2 : ℝ) ^ t • q) = (2 : ℝ) ^ (t + 1) • q := by
  rw [smul_smul, Real.rpow_add_one (by norm_num), mul_comm]

/-- `F^* g_H = g_H` for the dilation `F(z) = 2z` (`#metric`): the pullback multiplies `g₀` by
`4`, while `|2z|⁻² = |z|⁻²/4`. The identity holds for every `z`, including the junk value
`z = 0`, where both sides vanish. -/
theorem gH_dilation_invariant (z u v : EuclideanSpace ℝ (Fin 4)) :
    gH ((2 : ℝ) • z) ((2 : ℝ) • u) ((2 : ℝ) • v) = gH z u v := by
  have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  simp only [gH, norm_smul, h2, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `F^* ω_H = ω_H` for the dilation `F(z) = 2z` (`#metric`), by the same cancellation of the
factor `4` as for `gH`. -/
theorem omegaH_dilation_invariant (z u v : EuclideanSpace ℝ (Fin 4)) :
    omegaH ((2 : ℝ) • z) ((2 : ℝ) • u) ((2 : ℝ) • v) = omegaH z u v := by
  have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  simp only [omegaH, omega0, Pi.smul_apply, smul_eq_mul, norm_smul, h2, PiLp.smul_apply]
  ring

/-- The norm square has derivative `2 ⟨z, ·⟩` at `z`. -/
private theorem hasFDerivAt_normSq (z : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
  (hasStrictFDerivAt_norm_sq z).hasFDerivAt

/-- The derivative of `log |x|²` at `z ≠ 0` is `L = (2/|z|²) ⟨z, ·⟩` (`#metric`). The hypothesis
`z ≠ 0` gives `|z|² ≠ 0`, where the logarithm is differentiable. -/
theorem hasFDerivAt_log_normSq {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => Real.log (‖x‖ ^ 2))
      ((2 / ‖z‖ ^ 2) • innerSL ℝ z) z := by
  have hpos : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  refine ((hasFDerivAt_normSq z).log hpos).congr_fderiv ?_
  ext u
  simp
  ring

/-- The derivative of the conformal factor `|x|⁻²` at `z ≠ 0` is `-|z|⁻² L`, where
`L = (2/|z|²) ⟨z, ·⟩` is the derivative of `log |x|²` (`#metric`). This is
`d(|z|⁻²) = -|z|⁻² d log |z|²`; the hypothesis `z ≠ 0` makes `|z|² ≠ 0`. -/
theorem hasFDerivAt_inv_normSq {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => (‖x‖ ^ 2)⁻¹)
      (-(‖z‖ ^ 2)⁻¹ • ((2 / ‖z‖ ^ 2) • innerSL ℝ z)) z := by
  have hpos : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  refine ((hasDerivAt_inv hpos).comp_hasFDerivAt z (hasFDerivAt_normSq z)).congr_fderiv ?_
  ext u
  simp
  field_simp

/-- The closedness defect `dω_H = d(|z|⁻²) ∧ ω₀ = -d log |z|² ∧ ω_H` (`#metric`), as an
identity of three-forms at each `z ≠ 0`. The left side is taken as the definition of `dω_H`;
the page's input `dω₀ = 0` is not formalized here. -/
theorem d_omegaH_eq {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0)
    (u v w : EuclideanSpace ℝ (Fin 4)) :
    wedge3 (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 4) => (‖x‖ ^ 2)⁻¹) z) omega0 u v w =
      wedge3 (-fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 4) => Real.log (‖x‖ ^ 2)) z)
        (omegaH z) u v w := by
  rw [(hasFDerivAt_inv_normSq hz).fderiv, (hasFDerivAt_log_normSq hz).fderiv]
  simp [wedge3, omegaH]
  ring

/-- At `z = (1, 0)`, i.e. `e₀`, the closedness defect is nonzero (`#metric`):
`d log |z|² = 2 dx¹` there, and `(d(|z|⁻²) ∧ ω₀)(e₀, e₂, e₃) = -2`. Only the summand
`dx² ∧ dy²` of `ω₀` contributes. -/
theorem d_omegaH_ne_zero_at_one_zero :
    (∀ u : EuclideanSpace ℝ (Fin 4),
      fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 4) => Real.log (‖x‖ ^ 2))
        (EuclideanSpace.single 0 1) u = 2 * u 0) ∧
    wedge3 (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 4) => (‖x‖ ^ 2)⁻¹)
        (EuclideanSpace.single 0 1)) omega0
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
      (EuclideanSpace.single 3 1) = -2 := by
  have he : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    simp
  rw [(hasFDerivAt_inv_normSq he).fderiv, (hasFDerivAt_log_normSq he).fderiv]
  refine ⟨fun u => ?_, ?_⟩
  · simp [EuclideanSpace.inner_single_left]
  · simp [wedge3, omega0, EuclideanSpace.inner_single_left]

/-- The evaluation table of `θ ∧ ω₀` (`#radial-loop-answer`): on the four triples
`(e₀, e₂, e₃)`, `(e₁, e₂, e₃)`, `(e₀, e₁, e₂)`, `(e₀, e₁, e₃)` it returns
`θ(e₀), θ(e₁), θ(e₂), θ(e₃)`. No hypothesis on `θ` is needed. -/
theorem wedge3_omega0_basis (θ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :
    wedge3 θ omega0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 3 1) = θ (EuclideanSpace.single 0 1) ∧
    wedge3 θ omega0 (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
        (EuclideanSpace.single 3 1) = θ (EuclideanSpace.single 1 1) ∧
    wedge3 θ omega0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1) = θ (EuclideanSpace.single 2 1) ∧
    wedge3 θ omega0 (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 3 1) = θ (EuclideanSpace.single 3 1) := by
  simp [wedge3, omega0]

/-- Wedging with `ω₀` is injective on real one-forms in complex dimension two
(`#radial-loop-answer`): if `θ ∧ ω₀ = 0` then `θ = 0`. The table `wedge3_omega0_basis` shows
`θ` vanishes on the standard basis. -/
theorem eq_zero_of_wedge3_omega0 {θ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    (h : ∀ u v w, wedge3 θ omega0 u v w = 0) : θ = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := wedge3_omega0_basis θ
  rw [h] at h0 h1 h2 h3
  have key : ∀ i : Fin 4, θ (EuclideanSpace.single i 1) = 0 := by
    intro i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact h3.symm
  have hlin : (θ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ) = 0 :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun i => by simpa using key i
  exact ContinuousLinearMap.coe_injective (by simpa using hlin)

/-- Injectivity of `θ ↦ θ ∧ (c ω₀)` for a scalar `c ≠ 0` (`#radial-loop-answer`). Since
`θ ∧ (c ω₀) = c (θ ∧ ω₀)`, the hypothesis `c ≠ 0` reduces this to `eq_zero_of_wedge3_omega0`. -/
theorem eq_zero_of_wedge3_smul_omega0 {θ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} {c : ℝ}
    (hc : c ≠ 0) (h : ∀ u v w, wedge3 θ (c • omega0) u v w = 0) : θ = 0 := by
  refine eq_zero_of_wedge3_omega0 fun u v w => ?_
  have hw : wedge3 θ (c • omega0) u v w = c * wedge3 θ omega0 u v w := by
    simp only [wedge3, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h u v w] at hw
  exact (mul_eq_zero.mp hw.symm).resolve_left hc

/-- Wedging with the Hopf form `ω_H = |z|⁻² ω₀` is injective on real one-forms at each
`z ≠ 0` (`#radial-loop-answer`). The hypothesis `z ≠ 0` makes the factor `|z|⁻²` nonzero. -/
theorem eq_zero_of_wedge3_omegaH {θ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0)
    (h : ∀ u v w, wedge3 θ (omegaH z) u v w = 0) : θ = 0 :=
  eq_zero_of_wedge3_smul_omega0 (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))) h

/-- Along the radial path `z(t) = 2^t q` with `|q| = 1`, `log |z(t)|² = 2 t log 2`
(`#radial-loop-answer`). The hypothesis `|q| = 1` gives `|z(t)| = 2^t`. -/
theorem log_normSq_along_ray {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) (t : ℝ) :
    Real.log (‖(2 : ℝ) ^ t • q‖ ^ 2) = 2 * t * Real.log 2 := by
  rw [norm_smul, hq, mul_one, Real.norm_of_nonneg (by positivity), Real.log_pow,
    Real.log_rpow (by norm_num)]
  push_cast
  ring

/-- The period of `ϑ = -d log |z|²` on the radial loop (`#radial-loop-answer`): with
`|q| = 1`, minus the change of `log |z|²` from `t = 0` to `t = 1` along `z(t) = 2^t q` is
`-2 log 2`, and this number is nonzero. What is proved is this endpoint difference; that it
equals the line integral of `ϑ` (fundamental theorem of calculus) is not proved here. -/
theorem radial_loop_period {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1) :
    -(Real.log (‖(2 : ℝ) ^ (1 : ℝ) • q‖ ^ 2) - Real.log (‖(2 : ℝ) ^ (0 : ℝ) • q‖ ^ 2)) =
      -2 * Real.log 2 ∧ -2 * Real.log 2 ≠ 0 := by
  rw [log_normSq_along_ray hq, log_normSq_along_ray hq]
  exact ⟨by ring, mul_ne_zero (by norm_num) (Real.log_pos one_lt_two).ne'⟩

/-- Under the dilation the potential `log |z|²` changes by the additive constant `2 log 2`
(`#radial-loop-answer`), so its differential `ϑ = -d log |z|²` is dilation invariant. The
hypothesis `z ≠ 0` is needed for `log (4 |z|²) = log 4 + log |z|²`. -/
theorem log_normSq_dilation {z : EuclideanSpace ℝ (Fin 4)} (hz : z ≠ 0) :
    Real.log (‖(2 : ℝ) • z‖ ^ 2) = Real.log (‖z‖ ^ 2) + 2 * Real.log 2 := by
  have hpos : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h2 : ‖(2 : ℝ)‖ = 2 := by norm_num
  rw [norm_smul, h2, mul_pow, Real.log_mul (by norm_num) hpos, Real.log_pow]
  push_cast
  ring

end

end RicciFlow.Complex.HopfSurfaceClosedness
