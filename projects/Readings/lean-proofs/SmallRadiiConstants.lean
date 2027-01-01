/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Scalar constants in noncollapsing below the new surgery scale

Source: Foundations, Chapter 12, "Noncollapsing below the new surgery scale"
(`foundations/surgery-volume/small-radii.html`), following Kleiner–Lott, Sublemma 79.23.

The page enlarges a test ball until an obstruction appears, measures one ball of known
volume there, and carries the volume back to the original radius. This file proves the
scalar steps of that argument. The geometric inputs (Bishop–Gromov, the volume form
equation, the reciprocal scalar estimate, Bonnet–Myers, the canonical neighborhoods) are
**not proved here**: each theorem below takes the real-number inequality that such an
input supplies as a hypothesis, and proves the stated conclusion from it.

* `hypBallVolume u = 4π ∫₀ᵘ sinh² z dz` is the volume of a ball of radius `u` in the
  hyperbolic space of curvature `-1`. We prove `hypBallVolume u = π (sinh 2u − 2u)`,
  `ω₃ u³ ≤ hypBallVolume u` for `u ≥ 0` with `ω₃ = 4π/3`, and
  `ω₃ / hypBallVolume 1 = 4 / (3 (sinh 2 − 2))` (`#interior-ball`).
* Return from the stopping radius (`#radius-transfer`): the Bishop–Gromov inequality in
  units of `s`, taken as a hypothesis, gives
  `Vol B(p,r₀)/r₀³ ≥ [Vol B(p,s)/s³] · ω₃/V(1)`.
* Volume form and lengths (`#interior-ball`, `#inward-ball`): an integrand bounded by
  `6/s²` (resp. `2/s²` in absolute value) over a time interval of length at most `s²`
  gives the factor `e⁻⁶` (resp. a factor between `e⁻²` and `e²`).
* Inward move (`#curvature-contact`): `R₀ ≥ 1/(100 s²)` and the reciprocal estimate,
  taken as a hypothesis, give `1/√Q < 20 s` and `1/(400 s²) ≤ Q`.
* Trace inequality and reciprocal ODE (`#old-endpoint-ball`): `|Ric|² ≥ R²/3` in
  dimension three, and `k' ≥ (2/3) k²` with `k > 0` gives
  `1/k(t*) ≥ 1/k(T) + 2(T − t*)/3`, hence `H ≤ 1/(4θΔ)`.
* Degree bounds (`#pinched-history`, `#threshold-ball`, `#old-endpoint-ball`) with
  `C_θ = ω₃ π³ θ^{-3/2}`, and the local model ratio `1/(8 C₁³ C₂)` (`#local-model-ball`).
-/

namespace RicciFlow.Analysis.SmallRadiiConstants

open Real

/-- The volume `ω₃ = 4π/3` of the Euclidean unit ball in `ℝ³`. -/
noncomputable def omega3 : ℝ := 4 * Real.pi / 3

/-- The volume `V(u) = 4π ∫₀ᵘ sinh² z dz` of a ball of radius `u` in three-dimensional
hyperbolic space of sectional curvature `-1`; `sinh z` is the radial Jacobi factor. -/
noncomputable def hypBallVolume (u : ℝ) : ℝ := 4 * Real.pi * ∫ z in (0 : ℝ)..u, Real.sinh z ^ 2

/-- The degree constant `C_θ = ω₃ π³ θ^{-3/2}`. When `Ric ≥ 2θH g` on a closed
three-manifold, Bonnet–Myers bounds the diameter by `π/√(θH)`, and `C_θ H^{-3/2}` is the
Euclidean volume `ω₃ (π/√(θH))³` of a ball of that radius (that geometric statement is
not proved here). -/
noncomputable def degreeConstant (θ : ℝ) : ℝ := omega3 * Real.pi ^ 3 * θ ^ (-(3 / 2 : ℝ))

/-- Closed form of the hyperbolic ball volume: `V(u) = π (sinh 2u − 2u)` for every real
`u`. The antiderivative of `sinh² z = (cosh 2z − 1)/2` is `sinh(2z)/4 − z/2`. -/
theorem hypBallVolume_eq (u : ℝ) :
    hypBallVolume u = Real.pi * (Real.sinh (2 * u) - 2 * u) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun y => Real.sinh (2 * y) / 4 - y / 2) (Real.sinh x ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h2 := (h1.sinh.div_const 4).sub ((hasDerivAt_id' x).div_const 2)
    convert h2 using 1
    rw [Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hint : IntervalIntegrable (fun z => Real.sinh z ^ 2) MeasureTheory.volume 0 u :=
    (Real.continuous_sinh.pow 2).intervalIntegrable 0 u
  unfold hypBallVolume
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.sinh_zero, zero_div, sub_zero]
  ring

/-- Lower bound by the Euclidean ball: `ω₃ u³ ≤ V(u)` for `u ≥ 0`. It follows from
`z ≤ sinh z` for `z ≥ 0`, so `z² ≤ sinh² z` on `[0, u]`, and `∫₀ᵘ z² dz = u³/3`. -/
theorem omega3_mul_pow_le_hypBallVolume {u : ℝ} (hu : 0 ≤ u) :
    omega3 * u ^ 3 ≤ hypBallVolume u := by
  have hmono : (∫ z in (0 : ℝ)..u, z ^ 2) ≤ ∫ z in (0 : ℝ)..u, Real.sinh z ^ 2 := by
    apply intervalIntegral.integral_mono_on hu
    · exact (continuous_pow 2).intervalIntegrable 0 u
    · exact (Real.continuous_sinh.pow 2).intervalIntegrable 0 u
    · intro z hz
      exact pow_le_pow_left₀ hz.1 (Real.self_le_sinh_iff.mpr hz.1) 2
  have key : u ^ 3 / 3 ≤ ∫ z in (0 : ℝ)..u, Real.sinh z ^ 2 := by
    rw [integral_pow] at hmono
    norm_num at hmono
    linarith
  unfold hypBallVolume omega3
  have hpi : 0 ≤ 4 * Real.pi := by positivity
  linarith [mul_le_mul_of_nonneg_left key hpi]

/-- `V(1) > 0`, since `V(1) ≥ ω₃ > 0`. -/
theorem hypBallVolume_one_pos : 0 < hypBallVolume 1 := by
  have h := omega3_mul_pow_le_hypBallVolume (u := 1) zero_le_one
  have : 0 < omega3 := by unfold omega3; positivity
  linarith [show omega3 * (1 : ℝ) ^ 3 = omega3 by ring]

/-- The constant of the return step: `ω₃ / V(1) = 4 / (3 (sinh 2 − 2))`, from the closed
form `V(1) = π (sinh 2 − 2)`. (Numerically it is about `0.8196 < 1`; that value is not
proved here.) -/
theorem omega3_div_hypBallVolume_one :
    omega3 / hypBallVolume 1 = 4 / (3 * (Real.sinh 2 - 2)) := by
  have hV := hypBallVolume_one_pos
  have hform : hypBallVolume 1 = Real.pi * (Real.sinh 2 - 2) := by
    rw [hypBallVolume_eq]; norm_num
  have hs : Real.sinh 2 - 2 ≠ 0 := by
    intro h0
    rw [hform, h0, mul_zero] at hV
    exact lt_irrefl 0 hV
  rw [hform]
  unfold omega3
  field_simp

/-- Return from the stopping radius to the test radius (`#radius-transfer`). Let
`v₀ = Vol B(p,r₀)` and `vₛ = Vol B(p,s)`. The hypothesis is Bishop–Gromov in units of `s`
(for `sec ≥ −s⁻²`): `vₛ / V(1) ≤ v₀ / V(r₀/s)`; it is not proved here. With `r₀, s > 0` and
`vₛ ≥ 0`, the conclusion `[vₛ/s³] · ω₃/V(1) ≤ v₀/r₀³` uses only `ω₃ u³ ≤ V(u)` at
`u = r₀/s`. In the application `r₀ ≤ s`, but the algebra does not need it. -/
theorem volumeRatio_transfer {r₀ s v₀ vₛ : ℝ} (hr₀ : 0 < r₀) (hs : 0 < s) (hvₛ : 0 ≤ vₛ)
    (hBG : vₛ / hypBallVolume 1 ≤ v₀ / hypBallVolume (r₀ / s)) :
    vₛ / s ^ 3 * (omega3 / hypBallVolume 1) ≤ v₀ / r₀ ^ 3 := by
  have hu : 0 < r₀ / s := div_pos hr₀ hs
  have hω : 0 < omega3 := by unfold omega3; positivity
  have hVu : omega3 * (r₀ / s) ^ 3 ≤ hypBallVolume (r₀ / s) :=
    omega3_mul_pow_le_hypBallVolume hu.le
  have hVupos : 0 < hypBallVolume (r₀ / s) := lt_of_lt_of_le (by positivity) hVu
  have hV1 := hypBallVolume_one_pos
  rw [le_div_iff₀ (by positivity)]
  calc vₛ / s ^ 3 * (omega3 / hypBallVolume 1) * r₀ ^ 3
      = vₛ * (omega3 * (r₀ / s) ^ 3) / hypBallVolume 1 := by
        rw [div_pow]; field_simp
    _ ≤ vₛ * hypBallVolume (r₀ / s) / hypBallVolume 1 := by gcongr
    _ = vₛ / hypBallVolume 1 * hypBallVolume (r₀ / s) := by ring
    _ ≤ v₀ / hypBallVolume (r₀ / s) * hypBallVolume (r₀ / s) :=
        mul_le_mul_of_nonneg_right hBG hVupos.le
    _ = v₀ := div_mul_cancel₀ _ hVupos.ne'

/-- Volume form factor (`#interior-ball`). Under Ricci flow `dμ_{t₀}/dμ_t =
exp(−∫_t^{t₀} R)`. If the integrand `f` (the scalar curvature along a fixed point) is
interval integrable on `[t, t₀]`, bounded above by `6/s²` there, and the interval has length
at most `s²`, then `exp(−∫_t^{t₀} f) ≥ e⁻⁶`. Only the upper bound on `f` is used. -/
theorem exp_neg_six_le_exp_neg_integral {f : ℝ → ℝ} {t t₀ s : ℝ} (hs : 0 < s)
    (htt₀ : t ≤ t₀) (hlen : t₀ ≤ t + s ^ 2)
    (hf : IntervalIntegrable f MeasureTheory.volume t t₀)
    (hbound : ∀ τ ∈ Set.Icc t t₀, f τ ≤ 6 / s ^ 2) :
    Real.exp (-6) ≤ Real.exp (-(∫ τ in t..t₀, f τ)) := by
  have hmono : (∫ τ in t..t₀, f τ) ≤ ∫ _ in t..t₀, 6 / s ^ 2 :=
    intervalIntegral.integral_mono_on htt₀ hf intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hs2 : 0 < s ^ 2 := by positivity
  have hle : (t₀ - t) * (6 / s ^ 2) ≤ s ^ 2 * (6 / s ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [mul_div_cancel₀ _ hs2.ne'] at hle
  exact Real.exp_le_exp.mpr (by linarith)

/-- Length distortion (`#inward-ball`). For a fixed tangent vector,
`∂_t log |v| = −Ric(v,v)/|v|²`; if this rate `g` satisfies `|g| ≤ 2/s²` on `[t, t₀]` and
`t₀ − t ≤ s²`, then `e⁻² ≤ exp(∫_t^{t₀} g) ≤ e²`. No integrability hypothesis is needed:
the bound `|∫ g| ≤ (2/s²)(t₀ − t) ≤ 2` holds for Lean's interval integral in every case. -/
theorem exp_integral_mem_Icc {g : ℝ → ℝ} {t t₀ s : ℝ} (hs : 0 < s) (htt₀ : t ≤ t₀)
    (hlen : t₀ ≤ t + s ^ 2) (hbound : ∀ τ ∈ Set.Icc t t₀, |g τ| ≤ 2 / s ^ 2) :
    Real.exp (-2) ≤ Real.exp (∫ τ in t..t₀, g τ) ∧
      Real.exp (∫ τ in t..t₀, g τ) ≤ Real.exp 2 := by
  have hnorm : ‖∫ τ in t..t₀, g τ‖ ≤ 2 / s ^ 2 * |t₀ - t| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le htt₀] at hx
    rw [Real.norm_eq_abs]
    exact hbound x (Set.Ioc_subset_Icc_self hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t₀ - t)] at hnorm
  have hs2 : 0 < s ^ 2 := by positivity
  have hle : 2 / s ^ 2 * (t₀ - t) ≤ 2 / s ^ 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [div_mul_cancel₀ _ hs2.ne'] at hle
  have habs := (abs_le.mp (hnorm.trans hle))
  exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩

/-- Starting point of the inward move (`#curvature-contact`): if `s > 0` and the scalar
curvature `R₀` at the contact satisfies `R₀ ≥ 1/(100 s²)`, then `1/√R₀ ≤ 10 s`. -/
theorem one_div_sqrt_le_ten_mul {s R₀ : ℝ} (hs : 0 < s) (hR₀ : 1 / (100 * s ^ 2) ≤ R₀) :
    1 / Real.sqrt R₀ ≤ 10 * s := by
  have hR₀pos : 0 < R₀ := lt_of_lt_of_le (by positivity) hR₀
  have hsq : 0 < Real.sqrt R₀ := Real.sqrt_pos.mpr hR₀pos
  rw [div_le_iff₀ (by positivity)] at hR₀
  rw [div_le_iff₀ hsq]
  have hx2 : (10 * s * Real.sqrt R₀) ^ 2 = 100 * s ^ 2 * R₀ := by
    rw [mul_pow, Real.sq_sqrt hR₀pos.le]; ring
  nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 10) hs) hsq]

/-- The inward move (`#curvature-contact`). Let `s > 0`, `η e² α ≤ 1/4`,
`R₀ ≥ 1/(100 s²)` and `Q > 0`. The hypothesis
`1/√Q ≤ 1/√R₀ + ½ η e² α s` is the reciprocal scalar estimate along the short segment,
not proved here. The proof bounds `1/√Q ≤ 10 s + s/8`; the conclusion proved is
`1/√Q < 20 s` and `1/(400 s²) ≤ Q`. -/
theorem inward_move_bound {s R₀ Q η α : ℝ} (hs : 0 < s) (hηα : η * Real.exp 2 * α ≤ 1 / 4)
    (hR₀ : 1 / (100 * s ^ 2) ≤ R₀) (hQ : 0 < Q)
    (hmove : 1 / Real.sqrt Q ≤ 1 / Real.sqrt R₀ + 1 / 2 * η * Real.exp 2 * α * s) :
    1 / Real.sqrt Q < 20 * s ∧ 1 / (400 * s ^ 2) ≤ Q := by
  have h10 := one_div_sqrt_le_ten_mul hs hR₀
  have hshift : 1 / 2 * η * Real.exp 2 * α * s ≤ 1 / 4 * (s / 2) := by
    have : 1 / 2 * η * Real.exp 2 * α * s = η * Real.exp 2 * α * (s / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hηα (by positivity)
  have hlt : 1 / Real.sqrt Q < 20 * s := by linarith
  refine ⟨hlt, ?_⟩
  have hsq : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  rw [div_lt_iff₀ hsq] at hlt
  rw [div_le_iff₀ (by positivity)]
  have h2 := Real.sq_sqrt hQ.le
  nlinarith [mul_pos hs hsq]

/-- Trace inequality for three numbers: `(a + b + c)²/3 ≤ a² + b² + c²`. For the
eigenvalues of `Ric` in dimension three this reads `R²/3 ≤ |Ric|²` (the passage from
eigenvalues to the tensor is not proved here; see the matrix form below). -/
theorem sq_add_sq_add_sq_ge (a b c : ℝ) : (a + b + c) ^ 2 / 3 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- Matrix form of the trace inequality: for a symmetric real `3 × 3` matrix `A` (the
Ricci tensor in an orthonormal frame), `(tr A)²/3 ≤ tr(A A)`. For symmetric `A`,
`tr(A A) = Σ A_ij²` is the squared norm; that identity is used in the proof but not stated
as a separate result. -/
theorem trace_sq_div_three_le_trace_mul_self {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) : A.trace ^ 2 / 3 ≤ (A * A).trace := by
  simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hA.apply 0 1, hA.apply 0 2, hA.apply 1 2]
  nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 1 1 - A 2 2),
    sq_nonneg (A 0 0 - A 2 2), sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 1 2)]

/-- Reciprocal ODE (`#old-endpoint-ball`). Let `k` be positive and continuous on `[t, T]`,
with derivative `k'` on `(t, T)` satisfying `k' ≥ (2/3) k²` (the scalar equation at a
spatial minimum together with `|Ric|² ≥ R²/3`). Then
`1/k(T) + 2(T − t)/3 ≤ 1/k(t)`. Proof: `1/k + (2/3)x` has derivative
`−k'/k² + 2/3 ≤ 0`, so it is antitone. Positivity of `k` is needed: `k ≡ 0` satisfies the
differential inequality, but the conclusion would read `2(T − t)/3 ≤ 0`. -/
theorem inv_add_le_inv_of_deriv_ge {k k' : ℝ → ℝ} {t T : ℝ} (htT : t ≤ T)
    (hpos : ∀ x ∈ Set.Icc t T, 0 < k x) (hcont : ContinuousOn k (Set.Icc t T))
    (hderiv : ∀ x ∈ Set.Ioo t T, HasDerivAt k (k' x) x)
    (hode : ∀ x ∈ Set.Ioo t T, 2 / 3 * k x ^ 2 ≤ k' x) :
    1 / k T + 2 * (T - t) / 3 ≤ 1 / k t := by
  set G : ℝ → ℝ := fun x => (k x)⁻¹ + 2 / 3 * x with hG
  have hGd : ∀ x ∈ Set.Ioo t T, HasDerivAt G (-k' x / k x ^ 2 + 2 / 3) x := by
    intro x hx
    have hk : k x ≠ 0 := (hpos x (Set.Ioo_subset_Icc_self hx)).ne'
    have h1 := (hderiv x hx).inv hk
    have h2 := (hasDerivAt_id' x).const_mul (2 / 3 : ℝ)
    exact (h1.add h2).congr_deriv (by ring)
  have hanti : AntitoneOn G (Set.Icc t T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t T)
    · exact (hcont.inv₀ fun x hx => (hpos x hx).ne').add
        ((continuous_const.mul continuous_id).continuousOn)
    · rw [interior_Icc]
      exact fun x hx => (hGd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hGd x hx).deriv]
      have hk2 : 0 < k x ^ 2 := by
        have := hpos x (Set.Ioo_subset_Icc_self hx); positivity
      have : 2 / 3 ≤ k' x / k x ^ 2 := by rw [le_div_iff₀ hk2]; exact hode x hx
      rw [neg_div]
      linarith
  have h := hanti (Set.left_mem_Icc.mpr htT) (Set.right_mem_Icc.mpr htT) htT
  simp only [hG] at h
  rw [one_div, one_div]
  linarith

/-- Consequence of the reciprocal ODE (`#old-endpoint-ball`). Under the hypotheses of
`inv_add_le_inv_of_deriv_ge`, if `T − t ≥ Δ > 0`, then `k(t) ≤ 3/(2Δ)`; if moreover
`θ > 0` and `H ≤ k(t)/(6θ)` (from `R ≥ 6θH` under `sec ≥ θH`, not proved here), then
`H ≤ 1/(4θΔ)`. -/
theorem max_scalar_le_of_deriv_ge {k k' : ℝ → ℝ} {t T Δ θ H : ℝ} (hΔ : 0 < Δ)
    (hΔT : Δ ≤ T - t) (hθ : 0 < θ) (hpos : ∀ x ∈ Set.Icc t T, 0 < k x)
    (hcont : ContinuousOn k (Set.Icc t T))
    (hderiv : ∀ x ∈ Set.Ioo t T, HasDerivAt k (k' x) x)
    (hode : ∀ x ∈ Set.Ioo t T, 2 / 3 * k x ^ 2 ≤ k' x) (hH : H ≤ k t / (6 * θ)) :
    k t ≤ 3 / (2 * Δ) ∧ H ≤ 1 / (4 * θ * Δ) := by
  have htT : t ≤ T := by linarith
  have hrec := inv_add_le_inv_of_deriv_ge htT hpos hcont hderiv hode
  have hkt : 0 < k t := hpos t (Set.left_mem_Icc.mpr htT)
  have hkT : 0 < 1 / k T := by
    have := hpos T (Set.right_mem_Icc.mpr htT); positivity
  have hk : 2 * Δ / 3 ≤ 1 / k t := by linarith
  rw [le_div_iff₀ hkt] at hk
  have hkt' : k t ≤ 3 / (2 * Δ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨hkt', ?_⟩
  calc H ≤ k t / (6 * θ) := hH
    _ ≤ 3 / (2 * Δ) / (6 * θ) := by gcongr
    _ = 1 / (4 * θ * Δ) := by field_simp; ring

/-- Division step shared by the degree bounds: if `c ≤ vol ≤ D/N` with `c, N > 0`, then
`N ≤ D/c`. Here `vol` is the volume of the component, `c` a lower volume bound and `D/N`
the upper bound from the universal cover. -/
theorem degree_le_div_of_volume_between {N vol c D : ℝ} (hc : 0 < c) (hN : 0 < N)
    (hlow : c ≤ vol) (hup : vol ≤ D / N) : N ≤ D / c := by
  have h := hlow.trans hup
  rw [le_div_iff₀ hN] at h
  rw [le_div_iff₀ hc]
  linarith

/-- Degree bound from a newly attached cap (`#pinched-history`). Assume `h, υ > 0`,
`N ≥ 0`, the cover bound `N · vol ≤ C_θ H^{-3/2}`, the cap scalar `H ≥ 1/(2h²)` and the cap
volume `vol ≥ υ h³` (all three not proved here). Then
`2^{-3/2} υ H^{-3/2} ≤ υ h³` and `N ≤ 2^{3/2} C_θ / υ`. The first inequality is
`(2h²H)^{3/2} ≥ 1`. -/
theorem degree_le_of_cap_ball {N vol H h υ θ : ℝ} (hh : 0 < h) (hυ : 0 < υ) (hN : 0 ≤ N)
    (hupper : N * vol ≤ degreeConstant θ * H ^ (-(3 / 2 : ℝ)))
    (hH : 1 / (2 * h ^ 2) ≤ H) (hvol : υ * h ^ 3 ≤ vol) :
    2 ^ (-(3 / 2 : ℝ)) * υ * H ^ (-(3 / 2 : ℝ)) ≤ υ * h ^ 3 ∧
      N ≤ 2 ^ (3 / 2 : ℝ) * degreeConstant θ / υ := by
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH
  set a : ℝ := (2 : ℝ) ^ (3 / 2 : ℝ) with ha_def
  set b : ℝ := H ^ (3 / 2 : ℝ) with hb_def
  have ha : 0 < a := Real.rpow_pos_of_pos two_pos _
  have hb : 0 < b := Real.rpow_pos_of_pos hHpos _
  have hh3 : (h ^ 2) ^ (3 / 2 : ℝ) = h ^ 3 := by
    rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
    norm_num
  have hkey : 1 ≤ a * h ^ 3 * b := by
    have h1 : 1 ≤ 2 * h ^ 2 * H := by
      rw [div_le_iff₀ (by positivity)] at hH; linarith
    have h2 := Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [Real.mul_rpow (by positivity) hHpos.le, Real.mul_rpow (by norm_num) (by positivity),
      hh3] at h2
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg hHpos.le]
  rw [Real.rpow_neg hHpos.le] at hupper
  rw [← ha_def, ← hb_def] at *
  have hfirst : a⁻¹ * υ * b⁻¹ ≤ υ * h ^ 3 := by
    rw [show a⁻¹ * υ * b⁻¹ = υ / (a * b) by ring, div_le_iff₀ (mul_pos ha hb)]
    nlinarith [mul_le_mul_of_nonneg_left hkey hυ.le]
  refine ⟨hfirst, ?_⟩
  have h3 : N * (a⁻¹ * υ * b⁻¹) ≤ degreeConstant θ * b⁻¹ :=
    (mul_le_mul_of_nonneg_left (hfirst.trans hvol) hN).trans hupper
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos ha hb).le
  have e1 : N * (a⁻¹ * υ * b⁻¹) * (a * b) = N * υ * (a⁻¹ * a) * (b⁻¹ * b) := by ring
  have e2 : degreeConstant θ * b⁻¹ * (a * b) = a * degreeConstant θ * (b⁻¹ * b) := by ring
  rw [e1, e2, inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne'] at h4
  rw [le_div_iff₀ hυ]
  linarith

/-- Degree bound at the curvature threshold (`#threshold-ball`). If
`κ λ³ m³ ≤ vol ≤ C_θ m³ / N` with `κ, λ, m, N > 0` (the lower bound from the proper test
ball of radius `λm`, the upper from the cover with `H = m⁻²`; both not proved here), then
`N ≤ C_θ / (κ λ³)`: the scale `m` cancels. -/
theorem degree_le_of_threshold_ball {N vol κ lam m θ : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    (hm : 0 < m) (hN : 0 < N) (hlow : κ * lam ^ 3 * m ^ 3 ≤ vol)
    (hup : vol ≤ degreeConstant θ * m ^ 3 / N) :
    N ≤ degreeConstant θ / (κ * lam ^ 3) := by
  have h := degree_le_div_of_volume_between (by positivity) hN hlow hup
  have hm3 : m ^ 3 ≠ 0 := by positivity
  rwa [IsUnit.mul_div_mul_right hm3.isUnit] at h

/-- Local model ball ratio (`#local-model-ball`). For `Q > 0`,
`C₂⁻¹ Q^{-3/2} / (2C₁/√Q)³ = 1/(8 C₁³ C₂)`: the powers of `Q` cancel. The identity holds
for all real `C₁, C₂` with Lean's conventions `x⁻¹ = 0` and `x / 0 = 0` at zero. -/
theorem local_model_ball_ratio {Q C₁ C₂ : ℝ} (hQ : 0 < Q) :
    C₂⁻¹ * Q ^ (-(3 / 2 : ℝ)) / (2 * C₁ / Real.sqrt Q) ^ 3 = 1 / (8 * C₁ ^ 3 * C₂) := by
  have hP : Real.sqrt Q ^ 3 = Q ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
    norm_num
  have hPpos : 0 < Q ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hQ _
  rw [div_pow, hP, Real.rpow_neg hQ.le, div_div_eq_mul_div, mul_assoc,
    inv_mul_cancel₀ hPpos.ne', mul_one]
  ring

end RicciFlow.Analysis.SmallRadiiConstants
