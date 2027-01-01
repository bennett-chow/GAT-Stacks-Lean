/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Leading profiles for slow convergence: the explicit power laws

Source: DG Stacks, `geometric-analysis/harmonic-maps/profile.html`, "Leading profiles for slow
convergence": the fold-out `#scalar-power` ("How is the size of a nonzero profile fixed?"), the
item `#result` (the leading field), the section `#example` (two cylinders) and its fold-out
`#coefficients` ("Find the polynomial and check the factor in its gradient").

On the page, a slowly converging harmonic-map heat flow has a displacement `z(t)` from its limit.
Choose an even `p ≥ 4` such that the energy derivatives of orders `1` through `p - 1` vanish at
zero along every null field, let `P` be the degree-`p` Taylor term (it may vanish identically),
and set `β = 1/(p - 2)`. In the first outcome of `#result`, `t^β z(t) → U ≠ 0` with
`∇P(U) = βU` and `t^{pβ} G(t) → P(U)`; positivity `P(U) > 0` is then a conclusion
(`euler_pos`), not an assumption on `P`. This file proves the explicit one-variable steps.

* **Scalar model (`#scalar-power`).** Fix `p : ℕ` with `p ≥ 3` (the page takes `p` even and
  `p ≥ 4`), `c > 0`, `v₀ > 0`, and write `m = p - 2 > 0`. For `P(v) = c v^p` the solution of
  `v' = -P'(v) = -p c v^{p-1}`, `v(0) = v₀`, is
  `v(t) = (v₀^{-m} + p m c t)^{-1/m}` (`scalarProfile`). For `t ≥ 0` it is positive, satisfies
  `v(t)^{-m} = v₀^{-m} + p m c t` and has derivative `-p c v(t)^{p-1}`. As `t → ∞`,
  `t^{1/m} v(t) → U = (p m c)^{-1/m}` (`leadingSize`), and `U` solves `P'(U) = U/m`, the scalar
  case of `∇P(U) = βU`.
* **Euler's identity (`#result`).** In a real inner product space, if `P` is differentiable at
  `U`, positively homogeneous of degree `p > 0` along the ray through `U`, and its derivative at
  `U` is `w ↦ β⟪U, w⟫` (that is, `∇P(U) = βU`), then `p P(U) = β‖U‖²`. Hence
  `P(U) = β‖U‖²/p > 0` when `β > 0` and `U ≠ 0`: this is the positivity of the third limit.
* **Two cylinders (`#example`).** The radii `r = (1 + 4t)^{-1/2}` and
  `q = (4^{2k-2} + 2k(k - 1)t)^{-1/(2k-2)}` (`k ≥ 2`) start at `r(0) = 1`, `q(0) = 1/4`, solve
  `r' = -2r³` and `q' = -k q^{2k-1}` for `t ≥ 0`, and are the scalar model with `c = 1/2`
  (`p = 4`, `v₀ = 1` and `p = 2k`, `v₀ = 1/4`). Hence `√t r → 1/2` and `√t q → 1/2` for `k = 2`,
  while for `k = 3`, `t^{1/4} q → 12^{-1/4}` and `√t q → ∞`. For all `t ≥ 0` the products
  `√t r` and `√t q` (`k = 2`) stay strictly below `1/2`.
* **Gradient check (`#coefficients`).** For `P = π(b⁴ + d⁴)` and the squared integral norm
  `2π(b² + d²)`, each partial derivative of `P` is `2π` times `2b³` (resp. `2d³`), so the gradient
  in the integral pairing is `(2b³, 2d³)`; at `(1/2, 1/2)` it equals `(1/2)(b, d)`, and
  `P(1/2, 1/2) = π/8 = β‖U‖²/p` with `β = 1/2`, `p = 4`, `‖U‖² = π`.

The special clock `(1 + 2k(k - 1)t)^{-1/(2(k-1))}` with initial value `1` is
`CollarClocks.clockPow` (DG Stacks Lean, the related development, `RicciFlow/Analysis/CollarClocks.lean`,
for `collar.html`); this file treats a general degree, initial value and constant instead.

The geometric statements of the page (the alternative in `#result`, smooth convergence, the
null-field space, the product metric and its curvature) are *not proved here*.
-/

namespace RicciFlow.Analysis.LeadingProfilePowerLaw

open Filter Topology

/-! ### The scalar model -/

/-- The positive solution of `v' = -P'(v)` for `P(v) = c v^p`, with `v(0) = v₀`:
`v(t) = (v₀^{-m} + p m c t)^{-1/m}` where `m = p - 2` (real powers). It is meaningful for
`p ≥ 3`, `c > 0`, `v₀ > 0`, `t ≥ 0`, where the base is positive. -/
noncomputable def scalarProfile (p : ℕ) (c v₀ t : ℝ) : ℝ :=
  (v₀ ^ (-((p : ℝ) - 2)) + p * ((p : ℝ) - 2) * c * t) ^ (-1 / ((p : ℝ) - 2))

/-- The size of the leading profile, `U = (p m c)^{-1/m}` with `m = p - 2`: the limit of
`t^{1/m} v(t)` for the scalar model. -/
noncomputable def leadingSize (p : ℕ) (c : ℝ) : ℝ :=
  (p * ((p : ℝ) - 2) * c) ^ (-1 / ((p : ℝ) - 2))

/-- For `p ≥ 3`, `m = p - 2 > 0`. -/
lemma sub_two_pos {p : ℕ} (hp : 3 ≤ p) : 0 < (p : ℝ) - 2 := by
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- The exponent identity `(-1/m)(p - 1) = -1/m - 1`, since `p - 1 = m + 1`. -/
lemma exponent_identity {p : ℕ} (hp : 3 ≤ p) :
    -1 / ((p : ℝ) - 2) * ((p - 1 : ℕ) : ℝ) = -1 / ((p : ℝ) - 2) - 1 := by
  have hmm := mul_one_div_cancel (sub_two_pos hp).ne'
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  linear_combination (-1 : ℝ) * hmm

/-- The base `v₀^{-m} + p m c t` of the scalar model is positive for `c > 0`, `v₀ > 0`,
`t ≥ 0`. -/
lemma base_pos {p : ℕ} {c v₀ t : ℝ} (hp : 3 ≤ p) (hc : 0 < c) (hv₀ : 0 < v₀) (ht : 0 ≤ t) :
    0 < v₀ ^ (-((p : ℝ) - 2)) + p * ((p : ℝ) - 2) * c * t := by
  have h1 : 0 < v₀ ^ (-((p : ℝ) - 2)) := Real.rpow_pos_of_pos hv₀ _
  have h2 : 0 ≤ (p : ℝ) * ((p : ℝ) - 2) * c * t :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (sub_two_pos hp).le) hc.le) ht
  linarith

/-- The scalar profile is positive for `t ≥ 0` (a positive base to a real power). -/
theorem scalarProfile_pos {p : ℕ} {c v₀ t : ℝ} (hp : 3 ≤ p) (hc : 0 < c) (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) : 0 < scalarProfile p c v₀ t :=
  Real.rpow_pos_of_pos (base_pos hp hc hv₀ ht) _

/-- The scalar profile starts at `v₀`: `(v₀^{-m})^{-1/m} = v₀` because `m ≠ 0` (from
`p ≥ 3`) and `v₀ > 0`. -/
theorem scalarProfile_zero {p : ℕ} {c v₀ : ℝ} (hp : 3 ≤ p) (hv₀ : 0 < v₀) :
    scalarProfile p c v₀ 0 = v₀ := by
  have hexp : -((p : ℝ) - 2) * (-1 / ((p : ℝ) - 2)) = 1 := by
    rw [neg_div, neg_mul_neg, mul_one_div_cancel (sub_two_pos hp).ne']
  unfold scalarProfile
  rw [mul_zero, add_zero, ← Real.rpow_mul hv₀.le, hexp, Real.rpow_one]

/-- The conserved form of the scalar model: `v(t)^{-m} = v₀^{-m} + p m c t` for `t ≥ 0`, where
`m = p - 2`. The base is positive by `c > 0`, `v₀ > 0`, `t ≥ 0`. -/
theorem scalarProfile_rpow {p : ℕ} {c v₀ t : ℝ} (hp : 3 ≤ p) (hc : 0 < c) (hv₀ : 0 < v₀)
    (ht : 0 ≤ t) : scalarProfile p c v₀ t ^ (-((p : ℝ) - 2))
      = v₀ ^ (-((p : ℝ) - 2)) + p * ((p : ℝ) - 2) * c * t := by
  have hB := base_pos hp hc hv₀ ht
  have hexp : -1 / ((p : ℝ) - 2) * -((p : ℝ) - 2) = 1 := by
    rw [neg_div, neg_mul_neg, mul_comm, mul_one_div_cancel (sub_two_pos hp).ne']
  unfold scalarProfile
  rw [← Real.rpow_mul hB.le, hexp, Real.rpow_one]

/-- The scalar profile solves `v' = -P'(v) = -p c v^{p-1}` at every `t ≥ 0` (two-sided
derivative; the base is positive near `t`). The decisive identity is
`(-1/m)(p - 1) = -1/m - 1`, so `v^{p-1}` is the power `-1/m - 1` of the base. -/
theorem scalarProfile_hasDerivAt {p : ℕ} {c v₀ t : ℝ} (hp : 3 ≤ p) (hc : 0 < c)
    (hv₀ : 0 < v₀) (ht : 0 ≤ t) :
    HasDerivAt (scalarProfile p c v₀) (-(p * c * scalarProfile p c v₀ t ^ (p - 1))) t := by
  have hB := base_pos hp hc hv₀ ht
  have hmm := mul_one_div_cancel (sub_two_pos hp).ne'
  have h := (((hasDerivAt_id' t).const_mul ((p : ℝ) * ((p : ℝ) - 2) * c)).const_add
    (v₀ ^ (-((p : ℝ) - 2)))).rpow_const (p := -1 / ((p : ℝ) - 2)) (Or.inl hB.ne')
  refine h.congr_deriv ?_
  unfold scalarProfile
  rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, exponent_identity hp]
  linear_combination (-((p : ℝ) * c * (v₀ ^ (-((p : ℝ) - 2)) + p * ((p : ℝ) - 2) * c * t)
    ^ (-1 / ((p : ℝ) - 2) - 1))) * hmm

/-- The leading size `U = (p m c)^{-1/m}` is positive for `p ≥ 3` and `c > 0`. -/
theorem leadingSize_pos {p : ℕ} {c : ℝ} (hp : 3 ≤ p) (hc : 0 < c) : 0 < leadingSize p c :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (sub_two_pos hp)) hc) _

/-- The rescaled scalar profile converges: `t^{1/m} v(t) → U = (p m c)^{-1/m}` as `t → ∞`.
For `t > 0`, `t^{1/m} v(t) = (v₀^{-m}/t + p m c)^{-1/m}`; the base tends to `p m c > 0`
(this uses `c > 0` and `p ≥ 3`) and the real power is continuous there. -/
theorem tendsto_rpow_mul_scalarProfile {p : ℕ} {c v₀ : ℝ} (hp : 3 ≤ p) (hc : 0 < c)
    (hv₀ : 0 < v₀) :
    Tendsto (fun t => t ^ (1 / ((p : ℝ) - 2)) * scalarProfile p c v₀ t) atTop
      (𝓝 (leadingSize p c)) := by
  have hA : 0 < (p : ℝ) * ((p : ℝ) - 2) * c :=
    mul_pos (mul_pos (Nat.cast_pos.2 (by omega)) (sub_two_pos hp)) hc
  have key : ∀ t : ℝ, 0 < t → (v₀ ^ (-((p : ℝ) - 2)) * t⁻¹ + p * ((p : ℝ) - 2) * c)
      ^ (-1 / ((p : ℝ) - 2)) = t ^ (1 / ((p : ℝ) - 2)) * scalarProfile p c v₀ t := by
    intro t ht
    have hB := base_pos hp hc hv₀ ht.le
    have ht' : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have e1 : v₀ ^ (-((p : ℝ) - 2)) * t⁻¹ + p * ((p : ℝ) - 2) * c
        = t⁻¹ * (v₀ ^ (-((p : ℝ) - 2)) + p * ((p : ℝ) - 2) * c * t) := by
      linear_combination (-((p : ℝ) * ((p : ℝ) - 2) * c)) * ht'
    have e2 : (t ^ (-1 / ((p : ℝ) - 2)))⁻¹ = t ^ (1 / ((p : ℝ) - 2)) := by
      rw [neg_div, Real.rpow_neg ht.le, inv_inv]
    unfold scalarProfile
    rw [e1, Real.mul_rpow (inv_nonneg.2 ht.le) hB.le, Real.inv_rpow ht.le, e2]
  have h1 : Tendsto (fun t : ℝ => v₀ ^ (-((p : ℝ) - 2)) * t⁻¹ + p * ((p : ℝ) - 2) * c) atTop
      (𝓝 (v₀ ^ (-((p : ℝ) - 2)) * 0 + p * ((p : ℝ) - 2) * c)) :=
    (tendsto_inv_atTop_zero.const_mul _).add_const _
  rw [mul_zero, zero_add] at h1
  have h2 := h1.rpow_const (p := -1 / ((p : ℝ) - 2)) (Or.inl hA.ne')
  unfold leadingSize
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact key t ht

/-- The leading size solves the scalar gradient equation `P'(U) = U/m`, i.e.
`p c U^{p-1} = U/(p - 2)`: since `U^{-m} = p m c`, we get `p c U^{p-1} = p c U · U^m = U/m`.
This is `∇P(U) = βU` with `β = 1/(p - 2)` in one dimension. -/
theorem leadingSize_gradient {p : ℕ} {c : ℝ} (hp : 3 ≤ p) (hc : 0 < c) :
    p * c * leadingSize p c ^ (p - 1) = leadingSize p c / ((p : ℝ) - 2) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have hA : 0 < (p : ℝ) * ((p : ℝ) - 2) * c := mul_pos (mul_pos hp0 (sub_two_pos hp)) hc
  have hpp : (p : ℝ) * (p : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hp0.ne'
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  unfold leadingSize
  rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, exponent_identity hp, Real.rpow_sub hA,
    Real.rpow_one, div_eq_mul_inv ((p * ((p : ℝ) - 2) * c) ^ (-1 / ((p : ℝ) - 2))), mul_inv,
    mul_inv]
  linear_combination ((p * ((p : ℝ) - 2) * c) ^ (-1 / ((p : ℝ) - 2)) * ((p : ℝ) - 2)⁻¹ * c
    * c⁻¹) * hpp + ((p * ((p : ℝ) - 2) * c) ^ (-1 / ((p : ℝ) - 2)) * ((p : ℝ) - 2)⁻¹) * hcc

/-! ### Euler's identity for the leading polynomial -/

/-- **Euler's identity at a solution of `∇P(U) = βU`.** Let `P : E → ℝ` be differentiable at
`U` with derivative `P'`, positively homogeneous of degree `p > 0` along the ray through `U`
(`P(sU) = s^p P(U)` for `s > 0`), and suppose `P'(w) = β⟪U, w⟫` for every `w` (the gradient
equation `∇P(U) = βU`). Differentiating `s ↦ P(sU)` at `s = 1` in two ways gives
`p P(U) = P'(U) = β‖U‖²`, hence `P(U) = β‖U‖²/p`. The homogeneity step is Mathlib's
`HasFDerivAt.apply_self_eq_smul_of_eventuallyEq`, applied to the ray through `U`.
-/
theorem euler_value {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : E → ℝ} {P' : E →L[ℝ] ℝ} {U : E} {p : ℕ} {β : ℝ} (hp : 0 < p)
    (hP : HasFDerivAt P P' U) (hhom : ∀ s : ℝ, 0 < s → P (s • U) = s ^ p * P U)
    (hgrad : ∀ w : E, P' w = β * inner ℝ U w) : P U = β * ‖U‖ ^ 2 / p := by
  have he := hP.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_pow p (1 : ℝ)) (by
    filter_upwards [lt_mem_nhds one_pos] with s hs
    exact hhom s hs)
  rw [one_pow, mul_one, smul_eq_mul, hgrad, real_inner_self_eq_norm_sq] at he
  rw [eq_div_iff (Nat.cast_pos.2 hp).ne', mul_comm]
  exact he.symm

/-- **Positivity of the leading energy.** Under the hypotheses of `euler_value`, if moreover
`β > 0` and `U ≠ 0`, then `P(U) = β‖U‖²/p > 0`. On the page this is why the third limit
`t^{pβ} G(t) → P(U)` in `#result` is positive. -/
theorem euler_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : E → ℝ} {P' : E →L[ℝ] ℝ} {U : E} {p : ℕ} {β : ℝ} (hp : 0 < p) (hβ : 0 < β)
    (hU : U ≠ 0) (hP : HasFDerivAt P P' U)
    (hhom : ∀ s : ℝ, 0 < s → P (s • U) = s ^ p * P U)
    (hgrad : ∀ w : E, P' w = β * inner ℝ U w) : 0 < P U := by
  rw [euler_value hp hP hhom hgrad]
  exact div_pos (mul_pos hβ (pow_pos (norm_pos_iff.2 hU) 2)) (Nat.cast_pos.2 hp)

/-! ### The two-cylinder example -/

/-- The first radius `r(t) = (1 + 4t)^{-1/2}` of the two-cylinder example (squared radius
`1 + r⁴`), starting at `r = 1`. -/
noncomputable def firstRadius (t : ℝ) : ℝ := (1 + 4 * t) ^ (-(1 : ℝ) / 2)

/-- The second radius `q(t) = (4^{2k-2} + 2k(k - 1)t)^{-1/(2k-2)}` of the two-cylinder example
(squared radius `1 + q^{2k}`), starting at `q = 1/4`; meaningful for `k ≥ 2`. -/
noncomputable def secondRadius (k : ℕ) (t : ℝ) : ℝ :=
  ((4 : ℝ) ^ (2 * k - 2) + 2 * (k : ℝ) * ((k : ℝ) - 1) * t) ^ (-1 / (2 * (k : ℝ) - 2))

/-- The first radius is the scalar model with `p = 4`, `c = 1/2`, `v₀ = 1`. -/
theorem firstRadius_eq (t : ℝ) : firstRadius t = scalarProfile 4 (1 / 2) 1 t := by
  unfold firstRadius scalarProfile
  norm_num

/-- For `k ≥ 2` the second radius is the scalar model with `p = 2k`, `c = 1/2`, `v₀ = 1/4`:
`(1/4)^{-(2k-2)} = 4^{2k-2}` and `2k(2k - 2)/2 = 2k(k - 1)`. -/
theorem secondRadius_eq {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    secondRadius k t = scalarProfile (2 * k) (1 / 2) (1 / 4) t := by
  have h2k : ((2 * k : ℕ) : ℝ) - 2 = ((2 * k - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hbase : (1 / 4 : ℝ) ^ (-(((2 * k : ℕ) : ℝ) - 2)) = (4 : ℝ) ^ (2 * k - 2) := by
    rw [h2k, Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv,
      Real.rpow_natCast]
  unfold secondRadius scalarProfile
  rw [hbase, show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring]
  congr 2
  ring

/-- The first radius starts at `r(0) = 1`. -/
theorem firstRadius_zero : firstRadius 0 = 1 := by
  rw [firstRadius_eq, scalarProfile_zero (by norm_num) one_pos]

/-- The second radius starts at `q(0) = 1/4` for every `k ≥ 2`. -/
theorem secondRadius_zero {k : ℕ} (hk : 2 ≤ k) : secondRadius k 0 = 1 / 4 := by
  rw [secondRadius_eq hk, scalarProfile_zero (by omega) (by norm_num)]

/-- The first radius solves the height equation `r' = -2r³` for `t ≥ 0` (the scalar model with
`p c = 2`). The same clock with `k = 2` is `CollarClocks.clockPow 2` in the related development. -/
theorem firstRadius_hasDerivAt {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt firstRadius (-2 * firstRadius t ^ 3) t := by
  have h := scalarProfile_hasDerivAt (p := 4) (c := 1 / 2) (v₀ := 1) (by norm_num)
    (by norm_num) one_pos ht
  have hf : firstRadius = scalarProfile 4 (1 / 2) 1 := funext firstRadius_eq
  rw [hf]
  convert h using 1
  rw [show (4 - 1 : ℕ) = 3 from rfl]
  push_cast
  ring

/-- For `k ≥ 2` the second radius solves `q' = -k q^{2k-1}` for `t ≥ 0` (the scalar model with
`p = 2k`, `c = 1/2`, so `p c = k`). -/
theorem secondRadius_hasDerivAt {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (secondRadius k) (-(k * secondRadius k t ^ (2 * k - 1))) t := by
  have h := scalarProfile_hasDerivAt (p := 2 * k) (c := 1 / 2) (v₀ := 1 / 4) (by omega)
    (by norm_num) (by norm_num) ht
  have hf : secondRadius k = scalarProfile (2 * k) (1 / 2) (1 / 4) := funext (secondRadius_eq hk)
  rw [hf]
  convert h using 1
  push_cast
  ring

/-- `(a^n)^{-1/n} = a⁻¹` for `a > 0` and `n ≠ 0`. -/
lemma pow_rpow_neg_inv {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : n ≠ 0) :
    (a ^ n) ^ (-1 / (n : ℝ)) = a⁻¹ := by
  have hmm := mul_one_div_cancel (Nat.cast_ne_zero.2 hn : (n : ℝ) ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le,
    show (n : ℝ) * (-1 / n) = -1 by linear_combination (-1 : ℝ) * hmm, Real.rpow_neg_one]

/-- The leading size for `p = 4`, `c = 1/2` is `(4·2·½)^{-1/2} = 1/2`. -/
lemma leadingSize_four : leadingSize 4 (1 / 2) = 1 / 2 := by
  have h := pow_rpow_neg_inv (a := 2) (n := 2) two_pos two_ne_zero
  unfold leadingSize
  convert h using 2 <;> norm_num

/-- The leading size for `p = 6`, `c = 1/2` is `(6·4·½)^{-1/4} = 12^{-1/4}`. -/
lemma leadingSize_six : leadingSize 6 (1 / 2) = 12 ^ (-(1 : ℝ) / 4) := by
  unfold leadingSize
  congr 1 <;> norm_num

/-- `√t r(t) → 1/2`: the scalar limit with `p = 4` (`t^{1/2} = √t`) and `U = 1/2`. -/
theorem tendsto_sqrt_mul_firstRadius :
    Tendsto (fun t => Real.sqrt t * firstRadius t) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_rpow_mul_scalarProfile (p := 4) (c := 1 / 2) (v₀ := 1) (by norm_num)
    (by norm_num) one_pos
  rw [leadingSize_four] at h
  refine h.congr (fun t => ?_)
  rw [Real.sqrt_eq_rpow, firstRadius_eq]
  norm_num

/-- For `k = 2`, `√t q(t) → 1/2`: the scalar limit with `p = 4`, `v₀ = 1/4`, `U = 1/2`. -/
theorem tendsto_sqrt_mul_secondRadius_two :
    Tendsto (fun t => Real.sqrt t * secondRadius 2 t) atTop (𝓝 (1 / 2)) := by
  have h := tendsto_rpow_mul_scalarProfile (p := 4) (c := 1 / 2) (v₀ := 1 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  rw [leadingSize_four] at h
  refine h.congr (fun t => ?_)
  rw [Real.sqrt_eq_rpow, secondRadius_eq le_rfl]
  norm_num

/-- For `k = 3`, `t^{1/4} q(t) → 12^{-1/4}`: the scalar limit with `p = 6`, `m = 4`,
`U = (6·4·½)^{-1/4}`. -/
theorem tendsto_rpow_mul_secondRadius_three :
    Tendsto (fun t => t ^ (1 / 4 : ℝ) * secondRadius 3 t) atTop (𝓝 (12 ^ (-(1 : ℝ) / 4))) := by
  have h := tendsto_rpow_mul_scalarProfile (p := 6) (c := 1 / 2) (v₀ := 1 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  rw [leadingSize_six] at h
  refine h.congr (fun t => ?_)
  rw [secondRadius_eq (by norm_num)]
  norm_num

/-- For `k = 3`, `√t q(t) → ∞`: for `t > 0`, `√t q = t^{1/4} · (t^{1/4} q)`, a product of a
factor tending to `∞` and one tending to `12^{-1/4} > 0`. On the page this scalar
fact is read as the second outcome of `#result` (the rescaled norm diverges although the flow
converges); that geometric reading is not proved here. -/
theorem tendsto_sqrt_mul_secondRadius_three :
    Tendsto (fun t => Real.sqrt t * secondRadius 3 t) atTop atTop := by
  have h2 : Tendsto (fun t : ℝ => t ^ (1 / 4 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  have h3 := h2.atTop_mul_pos (by positivity : (0 : ℝ) < 12 ^ (-(1 : ℝ) / 4))
    tendsto_rpow_mul_secondRadius_three
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add ht]
  norm_num

/-- `√t (a + 4t)^{-1/2} < 1/2` for `a > 0` and `t ≥ 0`, because `2√t = √(4t) < √(a + 4t)`. -/
lemma sqrt_mul_rpow_lt {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    Real.sqrt t * (a + 4 * t) ^ (-(1 / 2 : ℝ)) < 1 / 2 := by
  have hpos : 0 < a + 4 * t := by linarith
  have hs : 0 < Real.sqrt (a + 4 * t) := Real.sqrt_pos.2 hpos
  have h1 : 2 * Real.sqrt t < Real.sqrt (a + 4 * t) := by
    rw [show 2 * Real.sqrt t = Real.sqrt (4 * t) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, div_lt_iff₀ hs]
  linarith

/-- `√t r(t) < 1/2` at every time `t ≥ 0`: `√t r = √(t/(1 + 4t))` and `t/(1 + 4t) < 1/4`. -/
theorem sqrt_mul_firstRadius_lt {t : ℝ} (ht : 0 ≤ t) : Real.sqrt t * firstRadius t < 1 / 2 := by
  rw [firstRadius, neg_div]
  exact sqrt_mul_rpow_lt one_pos ht

/-- For `k = 2`, `√t q(t) < 1/2` at every time `t ≥ 0`: here `q = (16 + 4t)^{-1/2}`. -/
theorem sqrt_mul_secondRadius_two_lt {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt t * secondRadius 2 t < 1 / 2 := by
  have e : secondRadius 2 t = (16 + 4 * t) ^ (-(1 / 2 : ℝ)) := by
    unfold secondRadius
    congr 1 <;> norm_num
  rw [e]
  exact sqrt_mul_rpow_lt (by norm_num) ht

/-! ### The gradient check for `P = π(b⁴ + d⁴)` -/

/-- The partial derivatives of `P(b, d) = π(b⁴ + d⁴)` are `2π · 2b³` and `2π · 2d³`. Since the
squared integral norm is `2π(b² + d²)`, the gradient of `P` in the integral pairing is
`(2b³, 2d³)`. -/
theorem twoCylinder_hasDerivAt (b d : ℝ) :
    HasDerivAt (fun x => Real.pi * (x ^ 4 + d ^ 4)) (2 * Real.pi * (2 * b ^ 3)) b ∧
      HasDerivAt (fun y => Real.pi * (b ^ 4 + y ^ 4)) (2 * Real.pi * (2 * d ^ 3)) d := by
  constructor
  · refine (((hasDerivAt_pow 4 b).add_const (d ^ 4)).const_mul Real.pi).congr_deriv ?_
    rw [show (4 - 1 : ℕ) = 3 from rfl]
    push_cast
    ring
  · refine (((hasDerivAt_pow 4 d).const_add (b ^ 4)).const_mul Real.pi).congr_deriv ?_
    rw [show (4 - 1 : ℕ) = 3 from rfl]
    push_cast
    ring

/-- At `(b, d) = (1/2, 1/2)` the gradient `(2b³, 2d³)` equals `(1/2)(b, d)` (so `β = 1/2`), and
Euler's value checks: `P(1/2, 1/2) = π/8 = β‖U‖²/p` with `p = 4` and
`‖U‖² = 2π(1/4 + 1/4) = π`. -/
theorem twoCylinder_check :
    2 * (1 / 2 : ℝ) ^ 3 = 1 / 2 * (1 / 2) ∧
      Real.pi * ((1 / 2 : ℝ) ^ 4 + (1 / 2) ^ 4) = Real.pi / 8 ∧
      Real.pi / 8 = 1 / 2 * (2 * Real.pi * ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2)) / 4 :=
  ⟨by norm_num, by ring, by ring⟩

end RicciFlow.Analysis.LeadingProfilePowerLaw
