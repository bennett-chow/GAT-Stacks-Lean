/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Radial test fields for the monotonicity formula

Source: "Radial tests for the monotonicity formula",
<https://ricciflow.org/threetheorems/geometric-measure-theory/radial-test.html>.

Fix a point `p` in a real inner product space and put `z = x - p` and `r = |z|`.
A radial test field has the form `X(x) = γ(r) z` for a real function `γ`.
Its directional derivative along a vector `e` is, as the page computes it,
`D_e X = γ e + γ'(r) (z · e / r) z`.

The results of this file are the algebra and one-variable calculus behind the page.

* `tangential_trace`: for an orthonormal frame `e_1, …, e_m` of an `m`-plane `S`, the
  tangential divergence `div_S X = Σ_i ⟨D_{e_i} X, e_i⟩` equals
  `m γ + (γ'/r) Σ_i (z · e_i)^2`. Here the vectors `D_{e_i} X` are given by the page's
  formula above; the derivative of `X` itself is not computed in this file.
* `tangential_sum_eq`: `Σ_i (z · e_i)^2 = r^2 - |z - π_S z|^2`, where
  `π_S z = Σ_i ⟨e_i, z⟩ e_i` (the orthogonal projection onto `S = span e`; that property is
  not proved here) and `z^⊥ = z - π_S z` (Pythagoras).
* `product_rule_weight`: `(r^m γ)' = r^{m-1} (m γ + r γ')`.
* `power_multiplier`: for `γ = r^{-m}` one has `γ' = -m r^{-m-1}`, hence
  `m γ + r γ' = 0` and `-γ'/r = m r^{-m-2}`.
* For `0 < s < b`, the multiplier `γ(r) = (max(r, s)^{-m} - b^{-m})_+` (the page's
  continuous multiplier; continuity is not proved here)
  is the constant `s^{-m} - b^{-m}` near every `r < s` (`inner_multiplier`), is
  differentiable with `m (r^{-m} - b^{-m}) + r γ' = -m b^{-m}` on the annulus `s < r < b`
  (`annulus_multiplier`), and vanishes for `r ≥ b` (`outer_multiplier`).

Not formalized here: the varifold identity `A(b) - A(s) = T(s, b) - (1/m) ∫ X · dλ`
obtained by testing the first variation with this field, and the smoothing of `γ` at the
joining spheres `r = s` and `r = b`, where `γ` is only Lipschitz. Also not assembled: the
combined formula `div_S X / m = s^{-m} 1_{r<s} - b^{-m} 1_{r<b} + 1_{s<r<b} |z^⊥|^2 / r^{m+2}`;
the divergence on `r < s`, including at the center, where `X` is linear; and the positivity
of `m r^{-m-2}`.
-/

namespace RicciFlow.Geometry.GMT.RadialDivergence

/-- **Tangential trace of a radial field.** Let `e` be an orthonormal family
`e_1, …, e_m` and let `γ, γ', r` be real numbers (the values `γ(r)`, `γ'(r)` and `r = |z|`).
The vector `γ • e_i + (γ' ⟨z, e_i⟩ / r) • z` is the page's formula for `D_{e_i} X` when
`X = γ(r) z`; this lemma takes these vectors as given data and does not differentiate `X`.
Their tangential trace is `m γ + (γ'/r) Σ_i ⟨z, e_i⟩^2`. Orthonormality gives
`⟨e_i, e_i⟩ = 1`. No sign condition on `r` is needed (division by `0` is `0` on both sides). -/
theorem tangential_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (e : Fin m → E) (z : E) (γ γ' r : ℝ) (he : Orthonormal ℝ e) :
    ∑ i, inner ℝ (γ • e i + (γ' * inner ℝ z (e i) / r) • z) (e i) =
      m * γ + γ' / r * ∑ i, inner ℝ z (e i) ^ 2 := by
  have h1 : ∀ i, inner ℝ (e i) (e i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, he.1 i]; norm_num
  simp only [inner_add_left, real_inner_smul_left, h1, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [mul_one, add_right_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Pythagoras for the tangential part.** For an orthonormal family `e_1, …, e_m`, put
`π z = Σ_i ⟨e_i, z⟩ e_i` (the orthogonal projection onto `span e`; that property is not
proved here). Then `Σ_i ⟨z, e_i⟩^2 = |z|^2 - |z - π z|^2`. Orthonormality is used to compute
`|π z|^2` and `⟨z, π z⟩`, both equal to the sum. -/
theorem tangential_sum_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (e : Fin m → E) (z : E) (he : Orthonormal ℝ e) :
    ∑ i, inner ℝ z (e i) ^ 2 = ‖z‖ ^ 2 - ‖z - ∑ i, inner ℝ (e i) z • e i‖ ^ 2 := by
  have hp : ‖∑ i, inner ℝ (e i) z • e i‖ ^ 2 = ∑ i, inner ℝ z (e i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, he.inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]; simp [sq]
  have hz : inner ℝ z (∑ i, inner ℝ (e i) z • e i) = ∑ i, inner ℝ z (e i) ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm]; ring
  rw [norm_sub_sq_real, hp, hz]; ring

/-- **Weighted product rule.** If `γ` has derivative `γ'` at `r > 0` and `m ≥ 1`, then
`ρ ↦ ρ^m γ(ρ)` has derivative `r^{m-1} (m γ(r) + r γ')` at `r`. The hypothesis `m ≥ 1`
lets us factor `r^m = r^{m-1} r`. -/
theorem product_rule_weight {γ : ℝ → ℝ} {γ' r : ℝ} (m : ℕ) (hm : 1 ≤ m) (_hr : 0 < r)
    (hγ : HasDerivAt γ γ' r) :
    HasDerivAt (fun ρ : ℝ => ρ ^ m * γ ρ) (r ^ (m - 1) * (m * γ r + r * γ')) r := by
  have := (hasDerivAt_pow m r).mul hγ
  convert this using 1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  push_cast
  ring

/-- **The power multiplier `γ = r^{-m}`.** At `r > 0` the derivative of `ρ ↦ ρ^{-m}` is
`γ' = -m r^{-m-1}`; then `m γ + r γ' = 0` (so `r^m γ` is constant) and
`-γ'/r = m r^{-m-2}`. The hypothesis `r > 0` gives differentiability and `r ≠ 0`. -/
theorem power_multiplier (m : ℕ) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun ρ : ℝ => ρ ^ (-(m : ℝ))) (-(m : ℝ) * r ^ (-(m : ℝ) - 1)) r ∧
      (m : ℝ) * r ^ (-(m : ℝ)) + r * (-(m : ℝ) * r ^ (-(m : ℝ) - 1)) = 0 ∧
      -(-(m : ℝ) * r ^ (-(m : ℝ) - 1)) / r = m * r ^ (-(m : ℝ) - 2) := by
  have h0 : r ≠ 0 := hr.ne'
  have h1 : r ^ (-(m : ℝ) - 1) = r ^ (-(m : ℝ)) / r := Real.rpow_sub_one h0 _
  have h2 : r ^ (-(m : ℝ) - 2) = r ^ (-(m : ℝ)) / r ^ (2 : ℝ) := Real.rpow_sub hr _ _
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl h0), ?_, ?_⟩
  · rw [h1]; field_simp; ring
  · rw [h1, h2, Real.rpow_two]; field_simp

/-- **The multiplier on the annulus.** Let `0 < s < r < b` and
`γ(ρ) = (max(ρ, s)^{-m} - b^{-m})_+`. Near `r` one has `γ(ρ) = ρ^{-m} - b^{-m}`, so
`γ'(r) = -m r^{-m-1}` and `m (r^{-m} - b^{-m}) + r γ'(r) = -m b^{-m}`, where `r^{-m} - b^{-m}`
is the value `γ(r)` (shown in the proof, not part of the statement). The hypothesis `s < r` makes
`max(ρ, s) = ρ` near `r`; `r < b` makes `ρ^{-m} - b^{-m} ≥ 0` near `r`. -/
theorem annulus_multiplier (m : ℕ) (s b r : ℝ) (hs : 0 < s) (hsr : s < r) (hrb : r < b) :
    HasDerivAt (fun ρ : ℝ => max (max ρ s ^ (-(m : ℝ)) - b ^ (-(m : ℝ))) 0)
        (-(m : ℝ) * r ^ (-(m : ℝ) - 1)) r ∧
      (m : ℝ) * (r ^ (-(m : ℝ)) - b ^ (-(m : ℝ))) + r * (-(m : ℝ) * r ^ (-(m : ℝ) - 1)) =
        -(m : ℝ) * b ^ (-(m : ℝ)) := by
  have hr : 0 < r := hs.trans hsr
  obtain ⟨hd, hz, -⟩ := power_multiplier m r hr
  refine ⟨?_, by linear_combination hz⟩
  refine (hd.sub_const (b ^ (-(m : ℝ)))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hsr hrb] with ρ hρ
  have hρs : max ρ s = ρ := max_eq_left hρ.1.le
  have hle : b ^ (-(m : ℝ)) ≤ ρ ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (hs.trans hρ.1) hρ.2.le (by simp)
  rw [hρs, max_eq_left (sub_nonneg.mpr hle)]

/-- **The multiplier inside the inner sphere.** Let `0 < s < b` and `0 ≤ r < s`. Then
`γ(r) = (max(r, s)^{-m} - b^{-m})_+ = s^{-m} - b^{-m}`, and the same holds for all `ρ`
near `r`, so `γ` is locally constant there (hence `γ' = 0`, not stated separately). The
hypothesis `s < b` makes `s^{-m} - b^{-m} ≥ 0`; `r < s` makes `max(ρ, s) = s` near `r`. -/
theorem inner_multiplier (m : ℕ) (s b r : ℝ) (hs : 0 < s) (hsb : s < b) (_hr : 0 ≤ r)
    (hrs : r < s) :
    (max (max r s ^ (-(m : ℝ)) - b ^ (-(m : ℝ))) 0 = s ^ (-(m : ℝ)) - b ^ (-(m : ℝ))) ∧
      ∀ᶠ ρ in nhds r, max (max ρ s ^ (-(m : ℝ)) - b ^ (-(m : ℝ))) 0 =
        s ^ (-(m : ℝ)) - b ^ (-(m : ℝ)) := by
  have hle : 0 ≤ s ^ (-(m : ℝ)) - b ^ (-(m : ℝ)) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hs hsb.le (by simp))
  have key : ∀ ρ, ρ < s →
      max (max ρ s ^ (-(m : ℝ)) - b ^ (-(m : ℝ))) 0 = s ^ (-(m : ℝ)) - b ^ (-(m : ℝ)) :=
    fun ρ hρ => by rw [max_eq_right hρ.le, max_eq_left hle]
  exact ⟨key r hrs, Filter.mem_of_superset (Iio_mem_nhds hrs) fun ρ hρ => key ρ hρ⟩

/-- **The multiplier outside the outer sphere.** Let `0 < s < b ≤ r`. Then
`γ(r) = (max(r, s)^{-m} - b^{-m})_+ = 0`, since `max(r, s) = r ≥ b > 0` and `ρ ↦ ρ^{-m}`
is nonincreasing on `(0, ∞)`. -/
theorem outer_multiplier (m : ℕ) (s b r : ℝ) (hs : 0 < s) (hsb : s < b) (hbr : b ≤ r) :
    max (max r s ^ (-(m : ℝ)) - b ^ (-(m : ℝ))) 0 = 0 := by
  have hb : 0 < b := hs.trans hsb
  rw [max_eq_left (hsb.le.trans hbr)]
  exact max_eq_right (sub_nonpos.mpr (Real.rpow_le_rpow_of_nonpos hb hbr (by simp)))

end RicciFlow.Geometry.GMT.RadialDivergence
