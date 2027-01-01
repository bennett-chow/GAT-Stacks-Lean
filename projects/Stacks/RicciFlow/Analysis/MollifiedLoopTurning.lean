/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Smoothing loops by averaging, and a rapidly turning lift

Source: Foundations, Curve-shortening ramps, "How smooth must a family of loops be?"
(`foundations/curve-shortening-ramps/smooth-family.html`, sections `#average`, `#kernel`,
`#project`, `#turning` and `#excursion`).

Throughout, `ρ : ℝ → ℝ` is an averaging weight on `[-1, 1]`, `δ` is the averaging radius,
and the average of a loop `B : ℝ → F` (with values in a real normed space `F`) is
`U(x) = ∫_{-1}^{1} ρ(r) B(x - δ r) dr`.

What is proved here.

* `#average`. If `ρ ≥ 0` on `[-1, 1]`, `∫_{-1}^{1} ρ = 1`, `ρ` is interval integrable,
  `g` is continuous, `δ ≥ 0` and `‖g (x + h) - g x‖ ≤ ε` for all `|h| ≤ δ`, then
  `‖∫_{-1}^{1} ρ(r) g(x - δ r) dr - g x‖ ≤ ε` (`norm_average_sub_le`). With `g = B'` this is
  the page's bound `|U'(x) - B'(x)| ≤ sup_{|h| ≤ δ} |B'(x + h) - B'(x)|`, once `U'` is known to
  be the average of `B'`; differentiation under the integral sign is not proved here. For
  the estimate comparing the average with the original value, assume that the real normed
  space `F` is complete, as it is for the Euclidean target here: on an incomplete space
  Mathlib's vector integral is `0`, and a nonzero constant then violates the bound. The
  estimate comparing two averages needs no completeness.
  Averages of two loops are at most `sup_y ‖B y - C y‖` apart
  (`norm_average_sub_average_le`), the case `j = 0` of the kernel estimate.
* `#kernel`. The substitution `y = x - δ r` gives
  `∫_{-1}^{1} f(r) dr = ∫_{x-δ}^{x+δ} δ⁻¹ f((x - y)/δ) dy` for `δ ≠ 0` (`integral_rescale`),
  hence the rescaled kernel form of `U` (`integral_kernel_eq`). For any `ρj` (standing for
  `ρ^{(j)}`) and `δ > 0`, the interval integral of `|δ⁻¹ δ⁻ʲ ρj((x - y)/δ)|` over
  `[x - δ, x + δ]` equals `δ⁻ʲ ∫_{-1}^{1} |ρj|` (`integral_abs_rescaled_kernel`). When `ρj` is
  integrable on `[-1, 1]`, as it is for the smooth kernel on the page, the identity gives the
  `L¹` norm. If `|ρj|` fails to be interval integrable, both displayed real integrals are `0`
  by Lean's convention; for example, when `ρj(r) = 1/|r|`, the integral of its absolute value
  diverges. (A non-integrable `ρj` can still have `|ρj|` integrable, e.g. a sign function
  `±1` on a non-measurable set, and then both sides are `2 δ⁻ʲ`.) Next,
  integrating any interval-integrable kernel `k` against two continuous loops with
  `‖B y - C y‖ ≤ η` gives a difference of norm at most `(∫ |k|) η`
  (`norm_kernel_integral_sub_le`). Together they give the page's bound
  `‖U_z^{(j)} - U_w^{(j)}‖_∞ ≤ δ⁻ʲ ‖ρ^{(j)}‖₁ ‖B_z - B_w‖_∞` once `U^{(j)}` is written as the
  integral of `B` against the `j`-th derivative of the rescaled kernel; that derivative
  formula is not proved here.
* `#project`. The identity
  `DP(V) V' - B' = DP(V) (V' - B') + (DP(V) - DP(B)) B'` for continuous linear maps with
  `DP(B) B' = B'` (`projection_formula`).
* `#turning`. In `ℝ³` (Euclidean norm) put `θ = 2πn`, `E(x) = (-sin θx, cos θx, 0)`,
  `U = (0, 0, 1)` and `S = (E + U)/√2`. Then `S' = (θ/√2)(-cos θx, -sin θx, 0)`, `|S| = 1`,
  `|S'| = 2πn/√2`, and `∫_0^1 |S'| = √2 π n` (`= 2πn/√2`, the page's value), which tends to
  infinity with `n`. On every interval of length `1/4` the integral of `|S'|` is
  `π n / (2√2)`, the amount the page uses in `#excursion`. Finally
  `(2πn)^j r₀ e^{-n} → 0` for every fixed `j` and `r₀` (the derivatives of the small circles).
  The formulas hold for every `n`; `E` is the tangent of a circle traced `n` times only for
  `n ≥ 1` (and the small circles need positive radius `r₀`). At `n = 0`, `E = (0, 1, 0)` is
  constant and only the vector formula is used.

Not proved here: the smoothing theorem of `#statement` itself, the area bound, the projection
to the manifold, and the construction of the family in `#excursion`.
-/

namespace RicciFlow.Analysis.MollifiedLoopTurning

/-- **Averaging is close to the original (C¹ step of `#average`).** Let `ρ ≥ 0` on `[-1, 1]`
with `∫_{-1}^{1} ρ = 1` (the normalization is what turns `g x` into the average of the constant
`g x`). If every shift of size at most `δ` moves `g` by at most `ε` at `x`, then the average
`∫_{-1}^{1} ρ(r) g(x - δ r) dr` is within `ε` of `g x`. Continuity of `g` and integrability of
`ρ` make the integrals meaningful; `δ ≥ 0` gives `|δ r| ≤ δ` for `r ∈ [-1, 1]`. The
normalization argument also needs `F` complete (as it is for the Euclidean target): on an
incomplete space the vector integral is `0` by convention, so the average of a nonzero
constant would not be that constant. -/
theorem norm_average_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ρ : ℝ → ℝ} (hρ0 : ∀ r ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ρ r)
    (hρ1 : (∫ r in (-1 : ℝ)..1, ρ r) = 1) (hρi : IntervalIntegrable ρ MeasureTheory.volume (-1) 1)
    {g : ℝ → F} (hg : Continuous g) {δ : ℝ} (hδ : 0 ≤ δ) (x : ℝ) {ε : ℝ}
    (hε : ∀ h : ℝ, |h| ≤ δ → ‖g (x + h) - g x‖ ≤ ε) :
    ‖(∫ r in (-1 : ℝ)..1, ρ r • g (x - δ * r)) - g x‖ ≤ ε := by
  have hcont : ContinuousOn (fun r : ℝ => g (x - δ * r)) (Set.uIcc (-1 : ℝ) 1) :=
    (by fun_prop : Continuous fun r : ℝ => g (x - δ * r)).continuousOn
  have hI : IntervalIntegrable (fun r => ρ r • g (x - δ * r)) MeasureTheory.volume (-1) 1 :=
    hρi.smul_continuousOn hcont
  have hI2 : IntervalIntegrable (fun r => ρ r • g x) MeasureTheory.volume (-1) 1 :=
    hρi.smul_continuousOn continuousOn_const
  have hgx : g x = ∫ r in (-1 : ℝ)..1, ρ r • g x := by
    rw [intervalIntegral.integral_smul_const, hρ1, one_smul]
  rw [hgx, ← intervalIntegral.integral_sub hI hI2]
  calc _ ≤ ∫ r in (-1 : ℝ)..1, ρ r * ε := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
          (Filter.Eventually.of_forall fun r hr => ?_) (hρi.mul_const ε)
        have hr' : r ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hρ0 r hr')]
        refine mul_le_mul_of_nonneg_left ?_ (hρ0 r hr')
        have hr1 : |r| ≤ 1 := abs_le.mpr ⟨hr'.1, hr'.2⟩
        have hshift : |-(δ * r)| ≤ δ := by
          rw [abs_neg, abs_mul, abs_of_nonneg hδ]
          exact mul_le_of_le_one_right hδ hr1
        have := hε (-(δ * r)) hshift
        rwa [← sub_eq_add_neg] at this
    _ = ε := by rw [intervalIntegral.integral_mul_const, hρ1, one_mul]

/-- **Averaging is 1-Lipschitz in the loop.** With the same weight `ρ`, the averages of two
continuous loops `B` and `C` at the same point and radius differ by at most `η` whenever
`‖B y - C y‖ ≤ η` for all `y`. Positivity and total mass one of `ρ` give the constant one. -/
theorem norm_average_sub_average_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ → ℝ} (hρ0 : ∀ r ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ρ r)
    (hρ1 : (∫ r in (-1 : ℝ)..1, ρ r) = 1) (hρi : IntervalIntegrable ρ MeasureTheory.volume (-1) 1)
    {B C : ℝ → F} (hB : Continuous B) (hC : Continuous C) (δ x : ℝ) {η : ℝ}
    (hη : ∀ y : ℝ, ‖B y - C y‖ ≤ η) :
    ‖(∫ r in (-1 : ℝ)..1, ρ r • B (x - δ * r)) -
        (∫ r in (-1 : ℝ)..1, ρ r • C (x - δ * r))‖ ≤ η := by
  have hI (D : ℝ → F) (hD : Continuous D) :
      IntervalIntegrable (fun r => ρ r • D (x - δ * r)) MeasureTheory.volume (-1) 1 :=
    hρi.smul_continuousOn (by fun_prop : Continuous fun r : ℝ => D (x - δ * r)).continuousOn
  rw [← intervalIntegral.integral_sub (hI B hB) (hI C hC)]
  calc _ ≤ ∫ r in (-1 : ℝ)..1, ρ r * η := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
          (Filter.Eventually.of_forall fun r hr => ?_) (hρi.mul_const η)
        have hr' := hρ0 r (Set.Ioc_subset_Icc_self hr)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr']
        exact mul_le_mul_of_nonneg_left (hη _) hr'
    _ = η := by rw [intervalIntegral.integral_mul_const, hρ1, one_mul]

/-- **The substitution `y = x - δ r`.** For `δ ≠ 0` and any `f`,
`∫_{-1}^{1} f(r) dr = ∫_{x-δ}^{x+δ} δ⁻¹ f((x - y)/δ) dy`. No integrability is needed: both
sides are interval integrals related by an affine change of variables. -/
theorem integral_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {δ : ℝ}
    (hδ : δ ≠ 0) (f : ℝ → E) (x : ℝ) :
    (∫ r in (-1 : ℝ)..1, f r) = ∫ y in (x - δ)..(x + δ), (1 / δ) • f ((x - y) / δ) := by
  have hcancel : ∀ r : ℝ, (x - (x - δ * r)) / δ = r := fun r => by
    rw [sub_sub_cancel]
    exact mul_div_cancel_left₀ r hδ
  have h := intervalIntegral.integral_comp_sub_mul (fun y => f ((x - y) / δ)) (a := -1) (b := 1)
    hδ x
  simp only [hcancel, mul_one, mul_neg, sub_neg_eq_add] at h
  rw [h, intervalIntegral.integral_smul, one_div]

/-- **The rescaled kernel form of the average (`#kernel`).** For `δ > 0`,
`∫_{-1}^{1} ρ(r) B(x - δ r) dr = ∫_{x-δ}^{x+δ} δ⁻¹ ρ((x - y)/δ) B(y) dy`. Only the substitution
`y = x - δ r` is used; no support or integrability condition on `ρ` is needed. -/
theorem integral_kernel_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {δ : ℝ}
    (hδ : 0 < δ) (ρ : ℝ → ℝ) (B : ℝ → F) (x : ℝ) :
    (∫ r in (-1 : ℝ)..1, ρ r • B (x - δ * r)) =
      ∫ y in (x - δ)..(x + δ), (1 / δ) • (ρ ((x - y) / δ) • B y) := by
  have hback : ∀ y : ℝ, x - δ * ((x - y) / δ) = y := fun y => by
    rw [mul_div_cancel₀ (x - y) hδ.ne']
    ring
  rw [integral_rescale hδ.ne' (fun r => ρ r • B (x - δ * r)) x]
  simp only [hback]

/-- **Change of variables for the absolute rescaled kernel.** For `δ > 0`, any `ρj : ℝ → ℝ`
(in the page, `ρj = ρ^{(j)}`) and any `x`, the function `y ↦ δ⁻¹ δ⁻ʲ ρj((x - y)/δ)` has
interval integral of its absolute value over `[x - δ, x + δ]` equal to
`δ⁻ʲ ∫_{-1}^{1} |ρj|`. The sign `δ > 0` lets the factor `δ⁻¹ δ⁻ʲ` leave the absolute value.
When `ρj` is integrable on `[-1, 1]`, as it is for the smooth kernel on the page, the
identity gives the `L¹` norm. If `|ρj|` fails to be interval integrable, both displayed real
integrals are `0` by Lean's convention. For example, when `ρj(r) = 1/|r|`, the integral of its
absolute value diverges. -/
theorem integral_abs_rescaled_kernel {δ : ℝ} (hδ : 0 < δ) (ρj : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    (∫ y in (x - δ)..(x + δ), |1 / δ * δ⁻¹ ^ j * ρj ((x - y) / δ)|) =
      δ⁻¹ ^ j * ∫ r in (-1 : ℝ)..1, |ρj r| := by
  rw [← intervalIntegral.integral_const_mul,
    integral_rescale hδ.ne' (fun r => δ⁻¹ ^ j * |ρj r|) x]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [smul_eq_mul]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ),
    abs_of_pos (by positivity : (0 : ℝ) < δ⁻¹ ^ j)]
  ring

/-- **Kernel integrals are Lipschitz in the loop.** For `δ ≥ 0`, a kernel `k` interval integrable
on `[x - δ, x + δ]`, and continuous loops with `‖B y - C y‖ ≤ η` for all `y`,
`‖∫ k B - ∫ k C‖ ≤ (∫ |k|) η`, all integrals over `[x - δ, x + δ]`. With
`integral_abs_rescaled_kernel` this is the page's factor `δ⁻ʲ ‖ρ^{(j)}‖₁`. -/
theorem norm_kernel_integral_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ x : ℝ} (hδ : 0 ≤ δ) {k : ℝ → ℝ}
    (hk : IntervalIntegrable k MeasureTheory.volume (x - δ) (x + δ))
    {B C : ℝ → F} (hB : Continuous B) (hC : Continuous C) {η : ℝ}
    (hη : ∀ y : ℝ, ‖B y - C y‖ ≤ η) :
    ‖(∫ y in (x - δ)..(x + δ), k y • B y) - (∫ y in (x - δ)..(x + δ), k y • C y)‖ ≤
      (∫ y in (x - δ)..(x + δ), |k y|) * η := by
  have hab : x - δ ≤ x + δ := by linarith
  have hI (D : ℝ → F) (hD : Continuous D) :
      IntervalIntegrable (fun y => k y • D y) MeasureTheory.volume (x - δ) (x + δ) :=
    hk.smul_continuousOn hD.continuousOn
  rw [← intervalIntegral.integral_sub (hI B hB) (hI C hC), ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le hab
    (Filter.Eventually.of_forall fun y _ => ?_) (hk.abs.mul_const η)
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hη y) (abs_nonneg _)

/-- **The product formula after projection (`#project`).** If `DPB B' = B'` (the projection
fixes tangent vectors of the embedded loop), then for `H' = DPV V'`,
`H' - B' = DPV (V' - B') + (DPV - DPB) B'`. This is algebra in continuous linear maps. -/
theorem projection_formula {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DPV DPB : F →L[ℝ] F) (V' B' : F) (hB : DPB B' = B') :
    DPV V' - B' = DPV (V' - B') + (DPV - DPB) B' := by
  rw [map_sub, sub_apply, hB]
  abel

/-- The horizontal unit vector `E_n(x) = (-sin 2πnx, cos 2πnx, 0)` in `ℝ³` with the Euclidean
norm. For `n ≥ 1` it is the unit tangent of a circle of positive radius traced `n` times during
one unit of parameter. At `n = 0` it is the constant `(0, 1, 0)`, and only the formula is used.
-/
noncomputable def horizontalTangent (n : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin (2 * Real.pi * n * x), Real.cos (2 * Real.pi * n * x), 0]

/-- The unit vertical vector `U = (0, 0, 1)`. -/
noncomputable def verticalUnit : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The unit tangent `S = (E_n + U)/√2` of the lift whose vertical speed equals its horizontal
speed. -/
noncomputable def liftTangent (n : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt 2) • (horizontalTangent n x + verticalUnit)

/-- The first standard unit vector of `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def e₀ : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]

/-- The second standard unit vector. -/
noncomputable def e₁ : EuclideanSpace ℝ (Fin 3) := !₂[0, 1, 0]

/-- The third standard unit vector. -/
noncomputable def e₂ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The Euclidean norm of a vector given by its three coordinates. -/
theorem norm_vec3 (a b c : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- **Derivative of the lifted tangent.** `S'(x) = (2πn/√2) (-cos 2πnx, -sin 2πnx, 0)`. The
vertical part `U` is constant and drops out. -/
theorem hasDerivAt_liftTangent (n : ℕ) (x : ℝ) :
    HasDerivAt (liftTangent n)
      ((2 * Real.pi * n / Real.sqrt 2) •
        !₂[-Real.cos (2 * Real.pi * n * x), -Real.sin (2 * Real.pi * n * x), 0]) x := by
  set θ : ℝ := 2 * Real.pi * n with hθ
  have hfun : liftTangent n = fun y : ℝ => (1 / Real.sqrt 2) •
      ((-Real.sin (θ * y)) • e₀ + Real.cos (θ * y) • e₁ + e₂) := by
    funext y
    ext i
    fin_cases i <;> simp [liftTangent, horizontalTangent, verticalUnit, e₀, e₁, e₂, hθ]
  have hlin : HasDerivAt (fun y : ℝ => θ * y) θ x := by
    simpa using (hasDerivAt_id' x).const_mul θ
  have h := ((((hlin.sin).neg).smul_const e₀).add ((hlin.cos).smul_const e₁)).add_const e₂
  rw [hfun]
  convert h.const_smul (1 / Real.sqrt 2) using 1
  ext i
  fin_cases i <;> simp [e₀, e₁] <;> ring

/-- The lifted tangent is a unit vector: `|S| = 1`, since `sin² + cos² + 1 = 2`. -/
theorem norm_liftTangent (n : ℕ) (x : ℝ) : ‖liftTangent n x‖ = 1 := by
  have hsum : liftTangent n x = (1 / Real.sqrt 2) •
      !₂[-Real.sin (2 * Real.pi * n * x), Real.cos (2 * Real.pi * n * x), 1] := by
    ext i
    fin_cases i <;> simp [liftTangent, horizontalTangent, verticalUnit]
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [hsum, norm_smul, norm_vec3, neg_sq, Real.sin_sq_add_cos_sq, one_pow,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_cancel₀ h2.ne']

/-- **Speed of turning.** `|D_x S| = 2πn/√2` at every parameter. -/
theorem norm_deriv_liftTangent (n : ℕ) (x : ℝ) :
    ‖deriv (liftTangent n) x‖ = 2 * Real.pi * n / Real.sqrt 2 := by
  rw [(hasDerivAt_liftTangent n x).deriv, norm_smul, norm_vec3, neg_sq, neg_sq,
    Real.cos_sq_add_sin_sq, Real.norm_of_nonneg (by positivity)]
  norm_num

/-- **Total curvature of the lift.** `∫_0^1 |D_x S| dx = √2 π n`, which is the page's
`2πn/√2`. -/
theorem integral_norm_deriv_liftTangent (n : ℕ) :
    (∫ x in (0 : ℝ)..1, ‖deriv (liftTangent n) x‖) = Real.sqrt 2 * Real.pi * n := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  simp only [norm_deriv_liftTangent, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [div_eq_iff hne]
  linear_combination (-(Real.pi * n)) * h2

/-- **Turning on a quarter interval (`#excursion`).** On every parameter interval of length
`1/4` the lifted tangent turns by exactly `π n / (2√2)`. -/
theorem integral_norm_deriv_liftTangent_quarter (n : ℕ) (a : ℝ) :
    (∫ x in a..(a + 1 / 4), ‖deriv (liftTangent n) x‖) = Real.pi * n / (2 * Real.sqrt 2) := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  simp only [norm_deriv_liftTangent, intervalIntegral.integral_const, add_sub_cancel_left,
    smul_eq_mul]
  field_simp
  ring

/-- **Unbounded total curvature.** The total curvature `√2 π n` of the lifts tends to infinity,
although (`tendsto_circle_derivative_scale`) every derivative of the circles tends to zero. -/
theorem tendsto_integral_norm_deriv_liftTangent :
    Filter.Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..1, ‖deriv (liftTangent n) x‖)
      Filter.atTop Filter.atTop := by
  simp only [integral_norm_deriv_liftTangent]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)

/-- **The small circles converge smoothly to a point.** The `j`-th derivative of a circle of
radius `r₀ e^{-n}` traced `n` times has size `(2πn)^j r₀ e^{-n}`, and this tends to zero as
`n → ∞` for each fixed `j` and `r₀` (exponential decay beats the power). The formula for the
`j`-th derivative of the circle is not proved here. -/
theorem tendsto_circle_derivative_scale (r₀ : ℝ) (j : ℕ) :
    Filter.Tendsto (fun n : ℕ => (2 * Real.pi * n) ^ j * (r₀ * Real.exp (-(n : ℝ))))
      Filter.atTop (nhds 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
    tendsto_natCast_atTop_atTop).const_mul ((2 * Real.pi) ^ j * r₀)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  ring

end RicciFlow.Analysis.MollifiedLoopTurning
