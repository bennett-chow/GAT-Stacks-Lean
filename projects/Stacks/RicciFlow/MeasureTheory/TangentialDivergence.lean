/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # Tangential divergence and the radial test field

Source: Differential Geometry Stacks Project, Geometric Measure Theory,
`plane-jacobian#theorem` and `radial-test#choose`, `radial-test#table`.

Let `E` be a finite-dimensional real inner product space, `S` an `m`-dimensional subspace and
`B : E → E` linear (for a `C¹` field `X`, `B = DX(x)`). The *tangential divergence*
`div_S B` is the trace over `S` of the compression `π_S ∘ B ∘ ι_S`, where `ι_S` is the inclusion
and `π_S` the orthogonal projection. We prove:

* for every orthonormal basis `e₁, …, e_m` of `S`, `div_S B = ∑ᵢ ⟨eᵢ, B eᵢ⟩`; in particular the
  sum does not depend on the basis;
* `div_S B = tr(π_S ∘ B)`, the trace over all of `E`;
* for the radial field `X(x) = γ(r) z`, `z = x - p`, `r = |z| > 0`, with `γ` differentiable at `r`,
  `div_S DX(x) = m γ(r) + (γ'(r)/r) |π_S z|² = m γ + r γ' - (γ'/r) |z^⊥|²`, `z^⊥ = z - π_S z`;
* for `γ(r) = r^{-m} - b^{-m}`, `div_S DX(x) = m (-b^{-m} + |z^⊥|² / r^{m+2})`;
* the table of `radial-test#table`: for the truncated multiplier
  `γ(r) = (max(r,s)^{-m} - b^{-m})₊` with `0 < s < b`, at every `x` with `r ≠ s` and `r ≠ b`
  the field is differentiable and, when `m > 0`,
  `div_S DX / m = s^{-m} 1{r<s} - b^{-m} 1{r<b} + 1{s<r<b} |z^⊥|²/r^{m+2}`.

The last two are stated with `m` multiplied out, so they also hold (trivially) when `m = 0`;
divide by `m` only in positive dimension. For `m = 0` the truncated multiplier is identically
zero, so there is no derivative jump.
-/

namespace RicciFlow.MeasureTheory.TangentialDivergence

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The tangential divergence `div_S B` of a linear map `B : E → E` along a subspace `S`:
the trace, over `S`, of `π_S ∘ B ∘ ι_S`, where `ι_S : S → E` is the inclusion and
`π_S : E → S` is the orthogonal projection. For a vector field `X` and a plane `S` at `x`, the
first variation integrand is `div_S DX(x)`. No orientation or normalization enters: it is a
plain trace, so `div_S (id) = dim S`. -/
noncomputable def tangentialDivergence (S : Submodule ℝ E) (B : E →ₗ[ℝ] E) : ℝ :=
  LinearMap.trace ℝ S ((S.orthogonalProjectionOnto : E →ₗ[ℝ] S) ∘ₗ B ∘ₗ S.subtype)

/-- **Basis formula** (`plane-jacobian#theorem`). For every orthonormal basis `e` of `S`,
`div_S B = ∑ᵢ ⟨eᵢ, B eᵢ⟩`. Since the left side does not mention `e`, the sum is the same for
all orthonormal bases of `S`. -/
theorem tangentialDivergence_eq_sum_inner {ι : Type*} [Fintype ι] (S : Submodule ℝ E)
    (B : E →ₗ[ℝ] E) (e : OrthonormalBasis ι ℝ S) :
    tangentialDivergence S B = ∑ i, inner ℝ (e i : E) (B (e i)) := by
  rw [tangentialDivergence, LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **Trace formula** (`plane-jacobian#theorem`). `div_S B = tr(π_S ∘ B)`, the trace over all
of `E`, with `π_S` the orthogonal projection `E → E` onto `S`. -/
theorem tangentialDivergence_eq_trace_starProjection (S : Submodule ℝ E) (B : E →ₗ[ℝ] E) :
    tangentialDivergence S B = LinearMap.trace ℝ E ((S.starProjection : E →ₗ[ℝ] E) ∘ₗ B) := by
  rw [tangentialDivergence, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  rfl

/-- The tangential divergence is additive in the linear map. -/
theorem tangentialDivergence_add (S : Submodule ℝ E) (B C : E →ₗ[ℝ] E) :
    tangentialDivergence S (B + C) = tangentialDivergence S B + tangentialDivergence S C := by
  simp only [tangentialDivergence_eq_trace_starProjection, LinearMap.comp_add, map_add]

/-- The tangential divergence is homogeneous in the linear map. -/
theorem tangentialDivergence_smul (S : Submodule ℝ E) (c : ℝ) (B : E →ₗ[ℝ] E) :
    tangentialDivergence S (c • B) = c * tangentialDivergence S B := by
  simp only [tangentialDivergence_eq_trace_starProjection, LinearMap.comp_smul, map_smul,
    smul_eq_mul]

/-- The divergence of the identity (uniform dilation) along `S` is `m = dim S`. -/
theorem tangentialDivergence_id (S : Submodule ℝ E) :
    tangentialDivergence S LinearMap.id = Module.finrank ℝ S := by
  have h : (S.orthogonalProjectionOnto : E →ₗ[ℝ] S) ∘ₗ LinearMap.id ∘ₗ S.subtype =
      LinearMap.id := by
    ext v
    simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [tangentialDivergence, h, LinearMap.trace_id]

/-- The divergence of the rank-one map `v ↦ ℓ(v) w` along `S` is `ℓ(π_S w)`. -/
theorem tangentialDivergence_smulRight (S : Submodule ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (w : E) :
    tangentialDivergence S (ℓ.smulRight w) = ℓ (S.starProjection w) := by
  have h : (S.starProjection : E →ₗ[ℝ] E) ∘ₗ ℓ.smulRight w = ℓ.smulRight (S.starProjection w) := by
    ext v
    simp
  rw [tangentialDivergence_eq_trace_starProjection, h, LinearMap.trace_smulRight]

/-- `⟨z, π_S z⟩ = |π_S z|²`. -/
theorem inner_starProjection_self (S : Submodule ℝ E) (z : E) :
    ⟪z, S.starProjection z⟫ = ‖S.starProjection z‖ ^ 2 := by
  have h := S.re_inner_starProjection_eq_normSq z
  rw [real_inner_comm] at h
  simpa using h

/-- Pythagoras for the splitting `z = π_S z + z^⊥`: `|π_S z|² = |z|² - |z - π_S z|²`. -/
theorem norm_starProjection_sq (S : Submodule ℝ E) (z : E) :
    ‖S.starProjection z‖ ^ 2 = ‖z‖ ^ 2 - ‖z - S.starProjection z‖ ^ 2 := by
  have h0 : ⟪S.starProjection z, z - S.starProjection z⟫ = 0 := by
    rw [real_inner_comm]
    exact S.starProjection_inner_eq_zero z _ (S.starProjection_apply_mem z)
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [add_sub_cancel] at h
  rw [sq, sq, sq, h]
  ring

omit [FiniteDimensional ℝ E] in
/-- Away from its zero, the norm `y ↦ |y - p|` has derivative `v ↦ ⟨x - p, v⟩ / |x - p|`. -/
theorem hasFDerivAt_norm_sub {p x : E} (hx : x ≠ p) :
    HasFDerivAt (fun y => ‖y - p‖) ((1 / ‖x - p‖) • innerSL ℝ (x - p)) x := by
  have hz : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hsq : HasFDerivAt (fun y => ‖y - p‖ ^ 2)
      (2 • (innerSL ℝ (x - p)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id x).sub_const p).norm_sq
  have hne : ‖x - p‖ ^ 2 ≠ 0 := by positivity
  have h := hsq.sqrt hne
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_id,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp

omit [FiniteDimensional ℝ E] in
/-- The derivative of the radial field `X(y) = γ(|y - p|)(y - p)` at `x ≠ p`:
`DX(x) v = γ(r) v + (γ'/r) ⟨z, v⟩ z` with `z = x - p`, `r = |z|`. -/
theorem hasFDerivAt_radial {p x : E} (hx : x ≠ p) {γ : ℝ → ℝ} {γ' : ℝ}
    (hγ : HasDerivAt γ γ' ‖x - p‖) :
    HasFDerivAt (fun y => γ ‖y - p‖ • (y - p))
      (γ ‖x - p‖ • ContinuousLinearMap.id ℝ E
        + (γ' • ((1 / ‖x - p‖) • innerSL ℝ (x - p))).smulRight (x - p)) x := by
  have hc := hγ.comp_hasFDerivAt x (hasFDerivAt_norm_sub hx)
  exact hc.smul ((hasFDerivAt_id x).sub_const p)

/-- **Radial field** (`radial-test#choose`). Fix a center `p`, a point `x ≠ p`, and write
`z = x - p`, `r = |z| > 0`. Let `γ` be differentiable at `r` with derivative `γ'`. The field
`X(y) = γ(|y - p|) (y - p)` is differentiable at `x`, and with `m = dim S`,
`div_S DX(x) = m γ(r) + (γ'/r) |π_S z|² = m γ(r) + r γ' - (γ'/r) |z - π_S z|²`.
The hypothesis `x ≠ p` makes `r` differentiable at `x`; the second form uses
`|π_S z|² + |z - π_S z|² = r²`. -/
theorem tangentialDivergence_radial (S : Submodule ℝ E) {p x : E} (hx : x ≠ p) {γ : ℝ → ℝ}
    {γ' : ℝ} (hγ : HasDerivAt γ γ' ‖x - p‖) :
    DifferentiableAt ℝ (fun y => γ ‖y - p‖ • (y - p)) x ∧
    tangentialDivergence S (fderiv ℝ (fun y => γ ‖y - p‖ • (y - p)) x : E →ₗ[ℝ] E) =
      Module.finrank ℝ S * γ ‖x - p‖ + γ' / ‖x - p‖ * ‖S.starProjection (x - p)‖ ^ 2 ∧
    tangentialDivergence S (fderiv ℝ (fun y => γ ‖y - p‖ • (y - p)) x : E →ₗ[ℝ] E) =
      Module.finrank ℝ S * γ ‖x - p‖ + ‖x - p‖ * γ'
        - γ' / ‖x - p‖ * ‖x - p - S.starProjection (x - p)‖ ^ 2 := by
  have hz : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hr : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hX := hasFDerivAt_radial hx hγ
  have hdiv : tangentialDivergence S (fderiv ℝ (fun y => γ ‖y - p‖ • (y - p)) x : E →ₗ[ℝ] E) =
      Module.finrank ℝ S * γ ‖x - p‖ + γ' / ‖x - p‖ * ‖S.starProjection (x - p)‖ ^ 2 := by
    rw [hX.fderiv]
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      ContinuousLinearMap.coe_id, tangentialDivergence_add, tangentialDivergence_smul,
      tangentialDivergence_id]
    rw [ContinuousLinearMap.coe_smulRight, tangentialDivergence_smulRight]
    simp only [ContinuousLinearMap.coe_coe, smul_apply, innerSL_apply_apply,
      inner_starProjection_self, smul_eq_mul]
    ring
  refine ⟨hX.differentiableAt, hdiv, ?_⟩
  rw [hdiv, norm_starProjection_sq]
  field_simp
  ring

/-- For `0 < a ≤ c`, `c^{-m} ≤ a^{-m}`: negative powers decrease. -/
theorem zpow_neg_anti {a c : ℝ} (ha : 0 < a) (h : a ≤ c) (m : ℕ) :
    c ^ (-(m : ℤ)) ≤ a ^ (-(m : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos ha m) (pow_le_pow_left₀ ha.le h m)

/-- **The power multiplier** (`radial-test#table`, annulus). With `m = dim S`, a constant `b`,
and `γ(r) = r^{-m} - b^{-m}`, the field `X(y) = γ(|y - p|)(y - p)` is differentiable at every
`x ≠ p` and `div_S DX(x) = m (-b^{-m} + |z^⊥|² / r^{m+2})`, where `z = x - p`, `r = |z|` and
`z^⊥ = z - π_S z`. The choice of exponent `-m` makes `m γ + r γ' = -m b^{-m}` constant; the
remaining coefficient `-γ'/r = m r^{-m-2}` is nonnegative, and strictly positive when `m > 0`. -/
theorem tangentialDivergence_radial_power (S : Submodule ℝ E) {p x : E} (hx : x ≠ p) (b : ℝ) :
    DifferentiableAt ℝ (fun y => (‖y - p‖ ^ (-(Module.finrank ℝ S : ℤ))
      - b ^ (-(Module.finrank ℝ S : ℤ))) • (y - p)) x ∧
    tangentialDivergence S (fderiv ℝ (fun y => (‖y - p‖ ^ (-(Module.finrank ℝ S : ℤ))
      - b ^ (-(Module.finrank ℝ S : ℤ))) • (y - p)) x : E →ₗ[ℝ] E) =
      Module.finrank ℝ S * (-b ^ (-(Module.finrank ℝ S : ℤ))
        + ‖x - p - S.starProjection (x - p)‖ ^ 2 / ‖x - p‖ ^ (Module.finrank ℝ S + 2)) := by
  have hz : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hr : 0 < ‖x - p‖ := norm_pos_iff.mpr hz
  have hγ : HasDerivAt
      (fun t : ℝ => t ^ (-(Module.finrank ℝ S : ℤ)) - b ^ (-(Module.finrank ℝ S : ℤ)))
      (((-(Module.finrank ℝ S : ℤ) : ℤ) : ℝ) * ‖x - p‖ ^ (-(Module.finrank ℝ S : ℤ) - 1))
      ‖x - p‖ :=
    (hasDerivAt_zpow _ _ (Or.inl hr.ne')).sub_const _
  obtain ⟨hd, -, h2⟩ := tangentialDivergence_radial S hx hγ
  refine ⟨hd, ?_⟩
  rw [h2]
  have e1 : ‖x - p‖ ^ (-(Module.finrank ℝ S : ℤ)) = (‖x - p‖ ^ Module.finrank ℝ S)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have e2 : ‖x - p‖ ^ (-(Module.finrank ℝ S : ℤ) - 1)
      = (‖x - p‖ ^ Module.finrank ℝ S)⁻¹ * ‖x - p‖⁻¹ := by
    rw [zpow_sub₀ hr.ne', zpow_neg, zpow_natCast, zpow_one, div_eq_mul_inv]
  rw [e1, e2, pow_add]
  push_cast
  field_simp
  ring

/-- **The divergence table** (`radial-test#table`). Fix `0 < s < b`, `m = dim S`, and the
truncated multiplier `γ(r) = (max(r, s)^{-m} - b^{-m})₊`. For the field
`X(y) = γ(|y - p|)(y - p)` and any `x` whose distance `r = |x - p|` to the center is neither
`s` nor `b`, `X` is differentiable at `x` and
`div_S DX(x) = m (s^{-m} 1{r<s} - b^{-m} 1{r<b} + 1{s<r<b} |z^⊥|²/r^{m+2})`,
with `z = x - p` and `z^⊥ = z - π_S z`. This includes the center `x = p` (the field is linear
on the inner ball). The hypotheses `r ≠ s`, `r ≠ b` exclude the joining spheres where `γ'`
jumps; `0 < s` keeps the multiplier bounded; when `m > 0`, `s < b` makes it positive on the
inner ball (for `m = 0` it is identically zero). -/
theorem tangentialDivergence_radial_table (S : Submodule ℝ E) (p x : E) {s b : ℝ}
    (hs : 0 < s) (hsb : s < b) (hxs : ‖x - p‖ ≠ s) (hxb : ‖x - p‖ ≠ b) :
    DifferentiableAt ℝ (fun y => max ((max ‖y - p‖ s) ^ (-(Module.finrank ℝ S : ℤ))
      - b ^ (-(Module.finrank ℝ S : ℤ))) 0 • (y - p)) x ∧
    tangentialDivergence S (fderiv ℝ (fun y => max ((max ‖y - p‖ s) ^ (-(Module.finrank ℝ S : ℤ))
      - b ^ (-(Module.finrank ℝ S : ℤ))) 0 • (y - p)) x : E →ₗ[ℝ] E) =
      Module.finrank ℝ S * ((if ‖x - p‖ < s then s ^ (-(Module.finrank ℝ S : ℤ)) else 0)
        - (if ‖x - p‖ < b then b ^ (-(Module.finrank ℝ S : ℤ)) else 0)
        + (if s < ‖x - p‖ ∧ ‖x - p‖ < b then
            ‖x - p - S.starProjection (x - p)‖ ^ 2 / ‖x - p‖ ^ (Module.finrank ℝ S + 2)
          else 0)) := by
  set m := Module.finrank ℝ S with hm
  set X : E → E := fun y => max ((max ‖y - p‖ s) ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) 0 • (y - p)
    with hXdef
  have hb : 0 < b := hs.trans hsb
  have hnc : Continuous fun y : E => ‖y - p‖ := continuous_norm.comp (continuous_sub_right p)
  rcases lt_or_gt_of_ne hxs with h1 | h1
  · -- Inner ball: the field is the dilation `c (y - p)`, `c = s^{-m} - b^{-m} ≥ 0`.
    have hc : 0 ≤ s ^ (-(m : ℤ)) - b ^ (-(m : ℤ)) := sub_nonneg.mpr (zpow_neg_anti hs hsb.le m)
    have heq : X =ᶠ[nhds x] fun y => (s ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) • (y - p) := by
      filter_upwards [hnc.continuousAt.eventually_lt continuousAt_const h1] with y hy
      simp only [hXdef, max_eq_right hy.le, max_eq_left hc]
    have hX : HasFDerivAt X ((s ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) • ContinuousLinearMap.id ℝ E) x :=
      (((hasFDerivAt_id x).sub_const p).const_smul _).congr_of_eventuallyEq heq
    refine ⟨hX.differentiableAt, ?_⟩
    rw [hX.fderiv, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
      tangentialDivergence_smul, tangentialDivergence_id]
    simp only [h1, h1.trans hsb, not_lt.mpr h1.le, false_and, ↓reduceIte]
    ring
  rcases lt_or_gt_of_ne hxb with h2 | h2
  · -- Annulus: the field is `(r^{-m} - b^{-m}) z`.
    have heq : X =ᶠ[nhds x] fun y => (‖y - p‖ ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) • (y - p) := by
      filter_upwards [continuousAt_const.eventually_lt hnc.continuousAt h1,
        hnc.continuousAt.eventually_lt continuousAt_const h2] with y hy1 hy2
      have hc : 0 ≤ ‖y - p‖ ^ (-(m : ℤ)) - b ^ (-(m : ℤ)) :=
        sub_nonneg.mpr (zpow_neg_anti (hs.trans hy1) hy2.le m)
      simp only [hXdef, max_eq_left hy1.le, max_eq_left hc]
    have hx : x ≠ p := fun h => by simp [h] at h1; linarith
    obtain ⟨hd, hdiv⟩ := tangentialDivergence_radial_power S hx b
    refine ⟨hd.congr_of_eventuallyEq heq, ?_⟩
    rw [heq.fderiv_eq, hdiv]
    simp only [not_lt.mpr h1.le, h1, h2, and_self, ↓reduceIte]
    ring
  · -- Outside the outer ball the field vanishes.
    have heq : X =ᶠ[nhds x] fun _ => (0 : E) := by
      filter_upwards [continuousAt_const.eventually_lt hnc.continuousAt h2] with y hy
      have hc : ‖y - p‖ ^ (-(m : ℤ)) - b ^ (-(m : ℤ)) ≤ 0 :=
        sub_nonpos.mpr (zpow_neg_anti hb hy.le m)
      simp only [hXdef, max_eq_left (hsb.trans hy).le, max_eq_right hc, zero_smul]
    have hX : HasFDerivAt X (0 : E →L[ℝ] E) x := (hasFDerivAt_const 0 x).congr_of_eventuallyEq heq
    refine ⟨hX.differentiableAt, ?_⟩
    have h0 : tangentialDivergence S (0 : E →ₗ[ℝ] E) = 0 := by
      simpa using tangentialDivergence_smul S 0 0
    rw [hX.fderiv, ContinuousLinearMap.toLinearMap_zero, h0]
    simp only [not_lt.mpr (hsb.trans h2).le, not_lt.mpr h2.le, and_false, ↓reduceIte]
    ring

end RicciFlow.MeasureTheory.TangentialDivergence
