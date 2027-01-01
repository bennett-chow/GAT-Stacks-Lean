/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # The polar volume ratio is nonincreasing, without integrability hypotheses

Real-variable step behind the Bishop–Gromov relative volume comparison
(`harmonic-functions/volume.html`, items `#integrate`, `#shell`).

Let `(Θ, μ)` be a measure space (the unit sphere of directions) and let `j(r, θ) ≥ 0` be
jointly measurable and nonincreasing in the radius `r > 0` for each direction `θ` (for example
the density ratio `J(r, θ) / r^(n-1)`, set to zero past the cut point). Then the averaged ratio
`R ↦ ∫_Θ ∫₀¹ t^(n-1) j(R t, θ) dt dμ(θ)` is nonincreasing on `(0, ∞)`. Here `n - 1` is
subtraction in `ℕ`; write `m = n - 1`. After the substitution `r = R t` the averaged ratio is
`V(R) / R^(m+1)` for the polar volume `V(R) = ∫_Θ ∫₀^R r^m j(r, θ) dr dμ(θ)`. For `n ≥ 1` this
is `V(R) / R^n`, as in the geometric application. For `n = 0` it is `V(R) / R`, not `V(R) / R^0`:
with `j = 1`, one unit of angular mass and `R = 2`, the average is `1` while `V(2) / 2^0 = 2`.
The theorem itself holds for every `n : ℕ`.

The file `RicciFlow/Analysis/DensityRatio.lean` proves this when every inner and outer integral
is assumed finite, or when `j` is bounded and `μ` finite. Here no integrability, bound or
finiteness is assumed. Lean's integral is `0` for a non-integrable function, so the point is
that integrability does not depend on the radius. With `λ = R₁ / R₂ ∈ (0, 1]` the substitution
`t ↦ λ t` gives `∫₀¹ t^(n-1) j(R₁ t, θ) dt = λ^(-(n-1)) λ⁻¹ ∫₀^λ t^(n-1) j(R₂ t, θ) dt`.
Hence the inner integral at `R₁` lies between the inner integral at `R₂` and `λ^(-(n-1)-1)`
times it, and both are finite or both infinite; the same comparison then transfers outer
integrability between `R₁` and `R₂`. The identification of the Riemannian volume with the polar
integral is not formalized here.
-/

namespace RicciFlow.Analysis.PolarIntegralAntitone

open MeasureTheory Set Filter

/-- **Monotonicity of the integral with the junk value.** If `0 ≤ g ≤ f` almost everywhere and
integrability of `g` implies integrability of `f`, then `∫ g ≤ ∫ f`. If `f` is integrable this is
monotonicity of the integral; otherwise neither function is integrable and both integrals are
`0` by Lean's convention. -/
theorem integral_le_of_integrable_imp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hg : 0 ≤ᵐ[ν] g) (hgf : g ≤ᵐ[ν] f)
    (himp : Integrable g ν → Integrable f ν) :
    ∫ x, g x ∂ν ≤ ∫ x, f x ∂ν := by
  by_cases hf : Integrable f ν
  · exact integral_mono_of_nonneg hg hf hgf
  · rw [integral_undef hf, integral_undef fun h => hf (himp h)]

/-- **Change of scale, pointwise.** For `λ = R₁ / R₂` with `R₁ ≠ 0` and `R₂ ≠ 0`, the integrand
at radius `R₁` is `λ^(-(n-1))` times the integrand at radius `R₂` evaluated at `λ t`. Both
hypotheses are needed: for `R₁ = 0`, `R₂ = t = 1`, `n = 2` and `φ = 1` the left side is `1`,
while Lean evaluates the right side to `0` because `0⁻¹ = 0`. -/
theorem integrand_scale (φ : ℝ → ℝ) (n : ℕ) {R₁ R₂ : ℝ} (h1 : R₁ ≠ 0) (h2 : R₂ ≠ 0) (t : ℝ) :
    t ^ (n - 1) * φ (R₁ * t)
      = ((R₁ / R₂) ^ (n - 1))⁻¹ * ((R₁ / R₂ * t) ^ (n - 1) * φ (R₂ * (R₁ / R₂ * t))) := by
  have e : R₂ * (R₁ / R₂ * t) = R₁ * t := by field_simp
  have hc : (R₁ / R₂) ^ (n - 1) ≠ 0 := pow_ne_zero _ (div_ne_zero h1 h2)
  rw [e, mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **Integrability transfers to smaller radii.** For `0 < R₁`, `0 < R₂`, if
`t ↦ t^(n-1) φ(R₂ t)` is integrable on `[0, R₁/R₂]`, then `t ↦ t^(n-1) φ(R₁ t)` is integrable
on `[0, 1]`: by `integrand_scale` the latter is a constant times the former composed with
`t ↦ (R₁/R₂) t`. -/
theorem intervalIntegrable_scale {φ : ℝ → ℝ} (n : ℕ) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h2 : 0 < R₂)
    (hg : IntervalIntegrable (fun t => t ^ (n - 1) * φ (R₂ * t)) volume 0 (R₁ / R₂)) :
    IntervalIntegrable (fun t => t ^ (n - 1) * φ (R₁ * t)) volume 0 1 := by
  have hc0 : 0 < R₁ / R₂ := div_pos h1 h2
  have h := (hg.comp_mul_left (c := R₁ / R₂)).const_mul ((R₁ / R₂) ^ (n - 1))⁻¹
  rw [zero_div, div_self hc0.ne'] at h
  convert h using 1
  funext t
  exact integrand_scale φ n h1.ne' h2.ne' t

/-- **Change of scale for the inner integral.** For `0 < R₁`, `0 < R₂` and `λ = R₁ / R₂`,
`∫₀¹ t^(n-1) φ(R₁ t) dt = λ^(-(n-1)) λ⁻¹ ∫₀^λ t^(n-1) φ(R₂ t) dt`. The identity holds with Lean's
junk value as well, since both sides are integrals of the same function up to a linear change of
variable and a constant factor. -/
theorem integral_scale (φ : ℝ → ℝ) (n : ℕ) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h2 : 0 < R₂) :
    ∫ t in (0 : ℝ)..1, t ^ (n - 1) * φ (R₁ * t)
      = ((R₁ / R₂) ^ (n - 1))⁻¹ * (R₁ / R₂)⁻¹
        * ∫ t in (0 : ℝ)..(R₁ / R₂), t ^ (n - 1) * φ (R₂ * t) := by
  have hc0 : 0 < R₁ / R₂ := div_pos h1 h2
  have e : (fun t => t ^ (n - 1) * φ (R₁ * t))
      = fun t => ((R₁ / R₂) ^ (n - 1))⁻¹
        * ((R₁ / R₂ * t) ^ (n - 1) * φ (R₂ * (R₁ / R₂ * t))) :=
    funext (integrand_scale φ n h1.ne' h2.ne')
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun t => t ^ (n - 1) * φ (R₂ * t)) hc0.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [e, intervalIntegral.integral_const_mul, hsub, mul_assoc]

/-- **The inner integral is nonnegative.** If `φ(r) ≥ 0` for `r > 0` and `R > 0`, then
`∫₀¹ t^(n-1) φ(R t) dt ≥ 0`; the value at `t = 0` is irrelevant. -/
theorem inner_nonneg {φ : ℝ → ℝ} (n : ℕ) (hnn : ∀ r > (0 : ℝ), 0 ≤ φ r) {R : ℝ} (hR : 0 < R) :
    0 ≤ ∫ t in (0 : ℝ)..1, t ^ (n - 1) * φ (R * t) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_nonneg measurableSet_Ioc fun t ht =>
    mul_nonneg (pow_nonneg ht.1.le _) (hnn _ (mul_pos hR ht.1))

/-- **The inner integral is nonincreasing in the radius.** Let `φ ≥ 0` be nonincreasing on
`(0, ∞)` and `0 < R₁ ≤ R₂`. Then `∫₀¹ t^(n-1) φ(R₂ t) dt ≤ ∫₀¹ t^(n-1) φ(R₁ t) dt`. The integrands
compare pointwise on `(0, 1]` by monotonicity; integrability at `R₂` gives integrability at `R₁`
by `intervalIntegrable_scale`, so `integral_le_of_integrable_imp` applies. -/
theorem inner_antitone {φ : ℝ → ℝ} (n : ℕ) (hanti : AntitoneOn φ (Ioi 0))
    (hnn : ∀ r > (0 : ℝ), 0 ≤ φ r) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) :
    ∫ t in (0 : ℝ)..1, t ^ (n - 1) * φ (R₂ * t) ≤ ∫ t in (0 : ℝ)..1, t ^ (n - 1) * φ (R₁ * t) := by
  have h2 : 0 < R₂ := h1.trans_le h12
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  refine integral_le_of_integrable_imp ?_ ?_ ?_
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      mul_nonneg (pow_nonneg ht.1.le _) (hnn _ (mul_pos h2 ht.1))
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      mul_le_mul_of_nonneg_left (hanti (mul_pos h1 ht.1) (mul_pos h2 ht.1)
        (mul_le_mul_of_nonneg_right h12 ht.1.le)) (pow_nonneg ht.1.le _)
  · intro hg
    have hg' : IntervalIntegrable (fun t => t ^ (n - 1) * φ (R₂ * t)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hg
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegrable_scale n h1 h2 (hg'.mono_set ?_))
    rw [uIcc_of_le zero_le_one, uIcc_of_le (div_pos h1 h2).le]
    exact Icc_subset_Icc le_rfl ((div_le_one h2).2 h12)

/-- **Reverse bound for the inner integral.** Let `φ ≥ 0` be measurable and nonincreasing on
`(0, ∞)`, `0 < R₁ ≤ R₂` and `λ = R₁ / R₂`. Then
`∫₀¹ t^(n-1) φ(R₁ t) dt ≤ λ^(-(n-1)) λ⁻¹ ∫₀¹ t^(n-1) φ(R₂ t) dt`.
By `integral_scale` the left side is `λ^(-(n-1)) λ⁻¹ ∫₀^λ t^(n-1) φ(R₂ t) dt`, and enlarging
`[0, λ]` to `[0, 1]` uses `φ ≥ 0`. If the integrand at `R₂` is not integrable on `[0, 1]`, it is
not integrable on `[0, λ]` either: otherwise the integrand at `R₁` would be integrable and would
dominate it (here measurability of `φ` is used); then both sides are `0`. -/
theorem inner_le_mul {φ : ℝ → ℝ} (n : ℕ) (hφ : Measurable φ) (hanti : AntitoneOn φ (Ioi 0))
    (hnn : ∀ r > (0 : ℝ), 0 ≤ φ r) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ ≤ R₂) :
    ∫ t in (0 : ℝ)..1, t ^ (n - 1) * φ (R₁ * t)
      ≤ ((R₁ / R₂) ^ (n - 1))⁻¹ * (R₁ / R₂)⁻¹ * ∫ t in (0 : ℝ)..1, t ^ (n - 1) * φ (R₂ * t) := by
  have h2 : 0 < R₂ := h1.trans_le h12
  have hc0 : 0 < R₁ / R₂ := div_pos h1 h2
  have hc1 : R₁ / R₂ ≤ 1 := (div_le_one h2).2 h12
  rw [integral_scale φ n h1 h2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hg0 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ t ^ (n - 1) * φ (R₂ * t) := fun t ht =>
    mul_nonneg (pow_nonneg ht.1.le _) (hnn _ (mul_pos h2 ht.1))
  by_cases hg : IntervalIntegrable (fun t => t ^ (n - 1) * φ (R₂ * t)) volume 0 1
  · exact intervalIntegral.integral_mono_interval le_rfl hc0.le hc1
      (ae_restrict_of_forall_mem measurableSet_Ioc hg0) hg
  · have hgc : ¬ IntervalIntegrable (fun t => t ^ (n - 1) * φ (R₂ * t)) volume 0 (R₁ / R₂) := by
      intro hgc
      refine hg ((intervalIntegrable_scale n h1 h2 hgc).mono_fun ?_ ?_)
      · exact (by fun_prop : Measurable fun t : ℝ => t ^ (n - 1) * φ (R₂ * t)).aestronglyMeasurable
      · rw [uIoc_of_le zero_le_one]
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
        beta_reduce
        rw [Real.norm_of_nonneg (hg0 t ht), Real.norm_of_nonneg
          (mul_nonneg (pow_nonneg ht.1.le _) (hnn _ (mul_pos h1 ht.1)))]
        exact mul_le_mul_of_nonneg_left (hanti (mul_pos h1 ht.1) (mul_pos h2 ht.1)
          (mul_le_mul_of_nonneg_right h12 ht.1.le)) (pow_nonneg ht.1.le _)
    rw [intervalIntegral.integral_undef hg, intervalIntegral.integral_undef hgc]

/-- **The polar volume ratio is nonincreasing.** Let `μ` be any measure on the space `Θ` of
directions and let `j : ℝ × Θ → ℝ` be jointly measurable, with `j(r, θ) ≥ 0` for `r > 0` and
`r ↦ j(r, θ)` nonincreasing on `(0, ∞)` for each `θ`. Then
`R ↦ ∫_Θ ∫₀¹ t^(n-1) j(R t, θ) dt dμ(θ)` is nonincreasing on `(0, ∞)`.
No integrability, bound or finiteness of `μ` is assumed. For `0 < R₁ ≤ R₂` the inner integrals
satisfy `I(R₂, θ) ≤ I(R₁, θ) ≤ C I(R₂, θ)` with `C = (R₁/R₂)^(-(n-1)) (R₁/R₂)⁻¹`
(`inner_antitone`, which uses monotonicity and `j ≥ 0`; `inner_le_mul`, which also uses
measurability). So `θ ↦ I(R₁, θ)` is integrable exactly when `θ ↦ I(R₂, θ)` is: either both
outer integrals are genuine and compare by monotonicity, or both are Lean's junk value `0`.
Joint measurability makes `θ ↦ I(R₁, θ)` measurable. -/
theorem antitoneOn_polar_integral_of_nonneg {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (n : ℕ) (j : ℝ × Θ → ℝ) (hj : Measurable j)
    (hanti : ∀ θ, AntitoneOn (fun r => j (r, θ)) (Ioi 0))
    (hnonneg : ∀ r > (0 : ℝ), ∀ θ, 0 ≤ j (r, θ)) :
    AntitoneOn (fun R : ℝ => ∫ θ, (∫ t in (0 : ℝ)..1, t ^ (n - 1) * j (R * t, θ)) ∂μ)
      (Ioi 0) := by
  intro R₁ h1 R₂ h2 h12
  have h1' : 0 < R₁ := h1
  have hφ : ∀ θ, Measurable fun r => j (r, θ) := fun θ =>
    hj.comp (measurable_id.prodMk measurable_const)
  refine integral_le_of_integrable_imp
    (Eventually.of_forall fun θ => inner_nonneg n (fun r hr => hnonneg r hr θ) h2)
    (Eventually.of_forall fun θ => inner_antitone n (hanti θ) (fun r hr => hnonneg r hr θ) h1' h12)
    fun hi => ?_
  refine (hi.const_mul (((R₁ / R₂) ^ (n - 1))⁻¹ * (R₁ / R₂)⁻¹)).mono' ?_
    (Eventually.of_forall fun θ => ?_)
  · have hmeas : Measurable fun p : ℝ × Θ => p.1 ^ (n - 1) * j (R₁ * p.1, p.2) :=
      (measurable_fst.pow_const _).mul
        (hj.comp ((measurable_fst.const_mul R₁).prodMk measurable_snd))
    have h := hmeas.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact h.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (inner_nonneg n (fun r hr => hnonneg r hr θ) h1')]
    exact inner_le_mul n (hφ θ) (hanti θ) (fun r hr => hnonneg r hr θ) h1' h12

end RicciFlow.Analysis.PolarIntegralAntitone
