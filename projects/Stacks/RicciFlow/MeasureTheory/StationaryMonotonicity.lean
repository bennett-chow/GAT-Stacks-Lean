/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.TangentialDivergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The mass-ratio identity from the radial test field

Source: Differential Geometry Stacks Project, Geometric Measure Theory,
`radial-test#theorem` and `monotonicity#theorem` (first piece of the monotonicity formula).

Setting. `E` is a finite-dimensional real inner product space, `p ∈ E` a center and
`0 < s < b` two radii. An `m`-dimensional varifold is modelled by a measure `V` on a parameter
space `Ω` together with a point map `x : Ω → E` and a plane field `S : Ω → Submodule ℝ E` with
`dim S(ω) = m > 0`; its weight is the push-forward of `V` under `x`, so
`μ(closedBall p t) = V {ω | ‖x ω - p‖ ≤ t}`. Write `z = x - p`, `r = |z|`,
`z^⊥ = z - π_S z` and `A(t) = μ(closedBall p t) / t^m` for the mass ratio.

The test field is `X(y) = (max(r, s)^{-m} - b^{-m})₊ (y - p)`, and the first variation of `V`
along `X` is `δV(X) = ∫ div_S DX dV`. Integrating the divergence table of
`TangentialDivergence.tangentialDivergence_radial_table` gives, when the weight does not
charge the two spheres `r = s` and `r = b`,

  `A(b) - A(s) = ∫_{s<r<b} |z^⊥|² / r^{m+2} dV - (1/m) δV(X)`.

For a stationary varifold `δV(X) = 0`, so `A(s) ≤ A(b)`: the mass ratio is monotone.

The hypothesis that the spheres are null is what makes the identity exact: the divergence
table holds off the two spheres, where `DX` jumps. The annulus term is required to be
integrable; this is automatic when the plane field is measurable, since the integrand is
bounded by `s^{-m}` on a set of finite measure, but `Submodule ℝ E` carries no measurable
structure here, so we assume it.
-/

namespace RicciFlow.MeasureTheory.StationaryMonotonicity

open _root_.MeasureTheory RicciFlow.MeasureTheory.TangentialDivergence

/-- **The radial mass-ratio identity** (`radial-test#theorem`). Let `V` be a measure on `Ω`,
`x : Ω → E` measurable (the point map) and `S : Ω → Submodule ℝ E` a field of `m`-planes,
`m > 0`. Fix `p ∈ E` and `0 < s < b`, and suppose that the closed `b`-ball has finite mass and
that the spheres of radii `s` and `b` about `p` are `V`-null. With `r = ‖x - p‖`,
`z^⊥ = (x - p) - π_S (x - p)` and the test field
`X(y) = (max(‖y - p‖, s)^{-m} - b^{-m})₊ (y - p)`,

`μ(B̄_b)/b^m - μ(B̄_s)/s^m = ∫_{s<r<b} |z^⊥|²/r^{m+2} dV - (1/m) ∫ div_S DX dV`.

Uses: finiteness of the `b`-ball makes the two indicator terms integrable; null spheres let us
use the divergence table almost everywhere and identify open with closed balls; `m > 0` lets us
divide by `m`; integrability of the annulus term splits the integral. -/
theorem massRatio_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    (V : Measure Ω) (x : Ω → E) (S : Ω → Submodule ℝ E) (m : ℕ) (p : E) {s b : ℝ}
    (hx : Measurable x) (hdim : ∀ ω, Module.finrank ℝ (S ω) = m) (hm : 0 < m) (hs : 0 < s)
    (hsb : s < b) (hfin : V {ω | ‖x ω - p‖ ≤ b} ≠ ⊤) (hns : V {ω | ‖x ω - p‖ = s} = 0)
    (hnb : V {ω | ‖x ω - p‖ = b} = 0)
    (hint : Integrable (fun ω => if s < ‖x ω - p‖ ∧ ‖x ω - p‖ < b then
      ‖x ω - p - (S ω).starProjection (x ω - p)‖ ^ 2 / ‖x ω - p‖ ^ (m + 2) else 0) V) :
    V.real {ω | ‖x ω - p‖ ≤ b} / b ^ m - V.real {ω | ‖x ω - p‖ ≤ s} / s ^ m =
      ∫ ω, (if s < ‖x ω - p‖ ∧ ‖x ω - p‖ < b then
        ‖x ω - p - (S ω).starProjection (x ω - p)‖ ^ 2 / ‖x ω - p‖ ^ (m + 2) else 0) ∂V
      - 1 / m * ∫ ω, tangentialDivergence (S ω)
        (fderiv ℝ (fun y => max ((max ‖y - p‖ s) ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) 0 • (y - p))
          (x ω) : E →ₗ[ℝ] E) ∂V := by
  set f : Ω → ℝ := fun ω => if s < ‖x ω - p‖ ∧ ‖x ω - p‖ < b then
    ‖x ω - p - (S ω).starProjection (x ω - p)‖ ^ 2 / ‖x ω - p‖ ^ (m + 2) else 0 with hf
  have hr : Measurable fun ω => ‖x ω - p‖ := (hx.sub_const p).norm
  have hmeas_lt : ∀ t : ℝ, MeasurableSet {ω | ‖x ω - p‖ < t} := fun t =>
    hr measurableSet_Iio
  -- Almost every point lies off the two spheres.
  have hae : ∀ᵐ ω ∂V, ‖x ω - p‖ ≠ s ∧ ‖x ω - p‖ ≠ b := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (measure_union_null hns hnb)
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hω
    exact hω
  -- The divergence table, almost everywhere.
  have hdiv : (fun ω => tangentialDivergence (S ω)
      (fderiv ℝ (fun y => max ((max ‖y - p‖ s) ^ (-(m : ℤ)) - b ^ (-(m : ℤ))) 0 • (y - p))
        (x ω) : E →ₗ[ℝ] E)) =ᵐ[V] fun ω => (m : ℝ) *
      ({ω | ‖x ω - p‖ < s}.indicator (fun _ => s ^ (-(m : ℤ))) ω
        - {ω | ‖x ω - p‖ < b}.indicator (fun _ => b ^ (-(m : ℤ))) ω + f ω) := by
    filter_upwards [hae] with ω hω
    have h := (tangentialDivergence_radial_table (S ω) p (x ω) hs hsb hω.1 hω.2).2
    rw [hdim ω] at h
    rw [h, hf]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  -- Integrability of the two indicator terms.
  have hfin_lt : ∀ t, t ≤ b → V {ω | ‖x ω - p‖ < t} ≠ ⊤ := fun t ht =>
    ne_top_of_le_ne_top hfin (measure_mono fun ω (hω : _ < t) => (hω.trans_le ht).le)
  have hI : ∀ t (c : ℝ), t ≤ b → Integrable ({ω | ‖x ω - p‖ < t}.indicator (fun _ => c)) V :=
    fun t c ht => (integrable_indicator_iff (hmeas_lt t)).2 (integrableOn_const (hfin_lt t ht))
  -- Open and closed balls have the same mass at the two null spheres.
  have hball : ∀ t, V {ω | ‖x ω - p‖ = t} = 0 →
      V.real {ω | ‖x ω - p‖ < t} = V.real {ω | ‖x ω - p‖ ≤ t} := by
    intro t ht
    rw [measureReal_def, measureReal_def, measure_congr]
    rw [Filter.eventuallyEqSet_iff]
    have h0 : ∀ᵐ ω ∂V, ‖x ω - p‖ ≠ t := by
      rw [ae_iff]
      simpa only [not_not] using ht
    filter_upwards [h0] with ω hω
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hω⟩
  have hsub : Integrable (fun ω => {ω | ‖x ω - p‖ < s}.indicator (fun _ => s ^ (-(m : ℤ))) ω
      - {ω | ‖x ω - p‖ < b}.indicator (fun _ => b ^ (-(m : ℤ))) ω) V :=
    (hI s _ hsb.le).sub (hI b _ le_rfl)
  rw [integral_congr_ae hdiv, integral_const_mul, integral_add hsub hint,
    integral_sub (hI s _ hsb.le) (hI b _ le_rfl),
    integral_indicator_const _ (hmeas_lt s), integral_indicator_const _ (hmeas_lt b),
    hball s hns, hball b hnb]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [smul_eq_mul, zpow_neg, zpow_natCast]
  have hsm : s ^ m ≠ 0 := pow_ne_zero _ hs.ne'
  have hbm : b ^ m ≠ 0 := pow_ne_zero _ (hs.trans hsb).ne'
  field_simp
  ring

end RicciFlow.MeasureTheory.StationaryMonotonicity
