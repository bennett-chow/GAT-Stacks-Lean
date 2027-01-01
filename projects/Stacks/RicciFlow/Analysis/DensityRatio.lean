/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # Monotone density ratios and the flat polar integral

Real-variable steps behind the Bishop–Gromov relative volume comparison
(`harmonic-functions/volume.html`, items `#proof`, `#integrate`, `#shell`).

* **Ratio of Jacobians.** Let `J > 0` and a model `s > 0` be differentiable on `(0, c)`. If the
  logarithmic derivatives satisfy `J'/J ≤ (n - 1) s'/s`, then `J / s^(n-1)` is nonincreasing
  on `(0, c)`. In the flat model `s(t) = t` this says that `J / t^(n-1)` is nonincreasing.
* **Flat polar integral.** Let `(Θ, μ)` be a measure space (the unit sphere of directions) and
  let `j(r, θ)` be nonincreasing in `r > 0` for each direction `θ` (for example the density
  ratio `J / r^(n-1)`, set to zero past the cut point). Then
  `R ↦ ∫_Θ ∫₀¹ t^(n-1) j(R t, θ) dt dμ(θ)` is nonincreasing on `(0, ∞)`. Since the substitution
  `r = R t` gives `V(R) / R^n = ∫_Θ ∫₀¹ t^(n-1) j(R t, θ) dt dμ(θ)` for the polar expression
  `V(R) = ∫_Θ ∫₀^R J(r, θ) dr dμ(θ)`, this is the monotonicity of the volume ratio. The
  identification of the Riemannian volume with the polar integral is not formalized here.
  Only integrals of monotone functions are compared; nothing is differentiated, so the
  truncation at the cut locus causes no difficulty.
* **Derivative bound.** If `V(R) / R^n` is nonincreasing on `(0, ∞)` and `V` is differentiable
  at `s > 0`, then `V'(s) ≤ n V(s) / s`.
-/

namespace RicciFlow.Analysis.DensityRatio

open MeasureTheory Set Filter
open scoped Topology

/-- **Ratio of Jacobians is nonincreasing.** Let `J` (the Jacobian of the exponential map along a
geodesic) and `s` (the model Jacobian factor, for instance `sn_k`) be positive and differentiable on
`(0, c)`. If `J'/J ≤ (n - 1) s'/s` there, then `t ↦ J t / s t ^ (n - 1)` is nonincreasing on
`(0, c)`. The derivative of the ratio is `(J / s^(n-1)) (J'/J - (n - 1) s'/s)`: positivity of `J`
and `s` makes the first factor positive, and the logarithmic-derivative comparison makes the second
factor nonpositive. The exponent `n - 1` is natural-number subtraction; for `n = 0` it is `0`. -/
theorem antitoneOn_div_pow_of_logDeriv_le {J J' s s' : ℝ → ℝ} {c : ℝ} (n : ℕ)
    (hJ : ∀ t ∈ Ioo 0 c, 0 < J t) (hs : ∀ t ∈ Ioo 0 c, 0 < s t)
    (hJd : ∀ t ∈ Ioo 0 c, HasDerivAt J (J' t) t) (hsd : ∀ t ∈ Ioo 0 c, HasDerivAt s (s' t) t)
    (hlog : ∀ t ∈ Ioo 0 c, J' t / J t ≤ ((n - 1 : ℕ) : ℝ) * s' t / s t) :
    AntitoneOn (fun t => J t / s t ^ (n - 1)) (Ioo 0 c) := by
  set m := n - 1 with hm
  have hd : ∀ t ∈ Ioo 0 c, HasDerivAt (fun t => J t / s t ^ m)
      (J t / s t ^ m * (J' t / J t - (m : ℝ) * s' t / s t)) t := by
    intro t ht
    have h1 := (hJd t ht).div ((hsd t ht).pow m) (pow_pos (hs t ht) m).ne'
    convert h1 using 1
    have hJt := (hJ t ht).ne'
    have hst := (hs t ht).ne'
    simp only [Pi.pow_apply]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]
      simp only [pow_zero, Nat.cast_zero, zero_mul, one_pow, div_one, mul_one]
      field_simp
      ring
    · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
  have hint : interior (Ioo (0 : ℝ) c) = Ioo 0 c := interior_Ioo
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 c)
    (f' := fun t => J t / s t ^ m * (J' t / J t - (m : ℝ) * s' t / s t)) ?_ ?_ ?_
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [hint] at ht ⊢
    exact (hd t ht).hasDerivWithinAt
  · intro t ht
    rw [hint] at ht
    have := hlog t ht
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hJ t ht).le (pow_pos (hs t ht) m).le)
      (by linarith)

/-- **Flat case.** If `J > 0` is differentiable on `(0, c)` and `J'/J ≤ (n - 1)/t` there, then
`J t / t ^ (n - 1)` is nonincreasing on `(0, c)`. This is the case `s(t) = t` of
`antitoneOn_div_pow_of_logDeriv_le`, the model for nonnegative Ricci curvature. -/
theorem antitoneOn_div_pow_id_of_logDeriv_le {J J' : ℝ → ℝ} {c : ℝ} (n : ℕ)
    (hJ : ∀ t ∈ Ioo 0 c, 0 < J t) (hJd : ∀ t ∈ Ioo 0 c, HasDerivAt J (J' t) t)
    (hlog : ∀ t ∈ Ioo 0 c, J' t / J t ≤ ((n - 1 : ℕ) : ℝ) / t) :
    AntitoneOn (fun t => J t / t ^ (n - 1)) (Ioo 0 c) :=
  antitoneOn_div_pow_of_logDeriv_le (s := id) (s' := fun _ => 1) n hJ (fun _ ht => ht.1) hJd
    (fun t _ => hasDerivAt_id t) (fun t ht => by simpa only [id, mul_one] using hlog t ht)

/-- **Flat polar integral is nonincreasing.** Let `μ` be a measure on the space `Θ` of directions
and let `j(r, θ)` be nonincreasing in `r ∈ (0, ∞)` for each `θ`. Then the averaged ratio
`R ↦ ∫_Θ ∫₀¹ t^(n-1) j(R t, θ) dt dμ(θ)` is nonincreasing on `(0, ∞)`.
For `0 < R₁ ≤ R₂` and `0 < t ≤ 1` we have `R₁ t ≤ R₂ t`, so the integrands compare pointwise;
at `t = 0` both integrands equal `0^(n-1) j(0, θ)`. The two integrability hypotheses make the
inner and outer integrals genuine integrals (rather than the junk value `0`), so that
monotonicity of the integral applies. Neither sign nor measurability of `j` is used beyond them. -/
theorem antitoneOn_polar_integral {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (n : ℕ)
    (j : ℝ × Θ → ℝ) (hanti : ∀ θ, AntitoneOn (fun r => j (r, θ)) (Ioi 0))
    (hin : ∀ R > (0 : ℝ), ∀ θ,
      IntervalIntegrable (fun t : ℝ => t ^ (n - 1) * j (R * t, θ)) volume 0 1)
    (hout : ∀ R > (0 : ℝ),
      Integrable (fun θ => ∫ t in (0 : ℝ)..1, t ^ (n - 1) * j (R * t, θ)) μ) :
    AntitoneOn (fun R : ℝ => ∫ θ, (∫ t in (0 : ℝ)..1, t ^ (n - 1) * j (R * t, θ)) ∂μ)
      (Ioi 0) := by
  intro R₁ hR₁ R₂ hR₂ hR
  refine integral_mono (hout R₂ hR₂) (hout R₁ hR₁) fun θ => ?_
  refine intervalIntegral.integral_mono_on zero_le_one (hin R₂ hR₂ θ) (hin R₁ hR₁ θ) ?_
  intro t ht
  rcases ht.1.eq_or_lt with h0 | hpos
  · subst h0
    simp
  · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht.1 _)
    exact hanti θ (mul_pos hR₁ hpos) (mul_pos hR₂ hpos) (mul_le_mul_of_nonneg_right hR hpos.le)

/-- **Flat polar integral, bounded version.** Let `μ` be a finite measure on the space `Θ` of
directions, and let `j : (0, ∞) × Θ → [0, C]` be jointly measurable and nonincreasing in the
radius for each direction. Then `R ↦ ∫_Θ ∫₀¹ t^(n-1) j(R t, θ) dt dμ(θ)` is nonincreasing on
`(0, ∞)`. Measurability, the bound `0 ≤ j ≤ C` and finiteness of `μ` give the integrability needed
by `antitoneOn_polar_integral`: the inner integrand is bounded by `C` on `(0, 1]`, so the inner
integral lies in `[-C, C]`, and a bounded measurable function is integrable for a finite measure. -/
theorem antitoneOn_polar_integral_of_bounded {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsFiniteMeasure μ] (n : ℕ) (j : ℝ × Θ → ℝ) (C : ℝ) (hj : Measurable j)
    (hanti : ∀ θ, AntitoneOn (fun r => j (r, θ)) (Ioi 0))
    (hnonneg : ∀ r > (0 : ℝ), ∀ θ, 0 ≤ j (r, θ)) (hle : ∀ r > (0 : ℝ), ∀ θ, j (r, θ) ≤ C) :
    AntitoneOn (fun R : ℝ => ∫ θ, (∫ t in (0 : ℝ)..1, t ^ (n - 1) * j (R * t, θ)) ∂μ)
      (Ioi 0) := by
  have hbound : ∀ R > (0 : ℝ), ∀ θ, ∀ t ∈ Ioc (0 : ℝ) 1, ‖t ^ (n - 1) * j (R * t, θ)‖ ≤ C := by
    intro R hR θ t ht
    have h0 := hnonneg (R * t) (mul_pos hR ht.1) θ
    have h1 := hle (R * t) (mul_pos hR ht.1) θ
    have hp0 : 0 ≤ t ^ (n - 1) := pow_nonneg ht.1.le _
    have hp1 : t ^ (n - 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 h0)]
    nlinarith
  have hmeas : ∀ R : ℝ, Measurable fun p : ℝ × Θ => p.1 ^ (n - 1) * j (R * p.1, p.2) := by
    intro R
    exact (measurable_fst.pow_const _).mul (hj.comp ((measurable_fst.const_mul R).prodMk
      measurable_snd))
  refine antitoneOn_polar_integral μ n j hanti (fun R hR θ => ?_) (fun R hR => ?_)
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine IntegrableOn.of_bound (by simp) ?_ C ?_
    · exact ((hmeas R).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (hbound R hR θ)
  · refine Integrable.of_bound ?_ (C * |(1 : ℝ) - 0|) (Eventually.of_forall fun θ => ?_)
    · have h := (hmeas R).stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Ioc (0 : ℝ) 1))
      simp_rw [intervalIntegral.integral_of_le zero_le_one]
      exact h.aestronglyMeasurable
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      exact hbound R hR θ t ht

/-- **Derivative bound from a nonincreasing ratio.** If `V(R) / R^n` is nonincreasing on
`(0, ∞)` and `V` has derivative `V'` at `s > 0`, then `V' ≤ n V(s) / s`. The ratio
`g(R) = V(R)/R^n` has derivative `(V' sⁿ - n V(s) s^(n-1)) / s^(2n)` at `s`, which is `≤ 0`
because the right difference quotients of a nonincreasing function are `≤ 0`; multiplying by
`s^(n+1) > 0` gives the claim. -/
theorem deriv_le_of_antitoneOn_div_pow {V : ℝ → ℝ} {V' s : ℝ} (n : ℕ)
    (hV : AntitoneOn (fun R => V R / R ^ n) (Ioi 0)) (hs : 0 < s) (hd : HasDerivAt V V' s) :
    V' ≤ n * V s / s := by
  have hg := hd.div (hasDerivAt_pow n s) (pow_pos hs n).ne'
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi s) (lt_irrefl s)).1
    hg.hasDerivWithinAt
  have hnp : (V' * s ^ n - V s * (n * s ^ (n - 1))) / (s ^ n) ^ 2 ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hV.slope_nonpos hs (lt_trans hs hy)
  have hden : 0 < (s ^ n) ^ 2 := by positivity
  have hnum : V' * s ^ n - V s * (n * s ^ (n - 1)) ≤ 0 := by
    by_contra h
    push Not at h
    have := div_pos h hden
    linarith
  rw [le_div_iff₀ hs]
  rcases n with _ | k
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero] at hnum ⊢
    exact mul_nonpos_of_nonpos_of_nonneg hnum hs.le
  · rw [Nat.add_sub_cancel] at hnum
    have h2 : s ^ k * (V' * s - ((k + 1 : ℕ) : ℝ) * V s) ≤ 0 := by
      have e : s ^ k * (V' * s - ((k + 1 : ℕ) : ℝ) * V s)
          = V' * s ^ (k + 1) - V s * (((k + 1 : ℕ) : ℝ) * s ^ k) := by ring
      rw [e]
      exact hnum
    nlinarith [pow_pos hs k]

end RicciFlow.Analysis.DensityRatio
