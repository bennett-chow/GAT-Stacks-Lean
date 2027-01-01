/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.Information.Herbst

/-! # Herbst on a bounded parameter range

The Herbst argument needs the entropy inequality only for parameters in `(0, λ₀]`
to bound the centered exponential moment at `λ₀`. With Chernoff this bounds the
upper tail. This is the scalar part of Bamler III, `Lem_almost_linear_Gaussian`.
-/

set_option autoImplicit false
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace RicciFlow.Bamler.Structure
open ProbabilityTheory

/-- The scalar Herbst inequality on `[0, λ₀]`, from the differential inequality
on `(0, λ₀]` only. -/
theorem quadratic_bound_of_logarithmic_derivative_Icc
    {L : ℝ → ℝ} (hL : Differentiable ℝ L) (h0 : L 0 = 0) {c l : ℝ}
    (hd : ∀ r ∈ Ioc 0 l, r * deriv L r - L r ≤ c * r ^ 2) {r : ℝ} (hr : r ∈ Icc 0 l) :
    L r ≤ r * deriv L 0 + c * r ^ 2 := by
  have hl : 0 ≤ l := hr.1.trans hr.2
  have hds : Continuous (dslope L 0) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      exact continuousAt_dslope_same.mpr (hL 0)
    · exact (continuousAt_dslope_of_ne hz).mpr (hL z).continuousAt
  have hder (z : ℝ) (hz : 0 < z) :
      HasDerivAt (fun q => dslope L 0 q - c * q)
        ((deriv L z * z - L z)/z ^ 2 - c) z := by
    have h := ((hL z).hasDerivAt.div (hasDerivAt_id z) hz.ne').sub
      ((hasDerivAt_id z).const_mul c)
    simp only [id_eq, mul_one] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hz.ne'] with q hq
    simp only [dslope_of_ne L hq, slope_def_field, h0, sub_zero, Pi.sub_apply, Pi.div_apply,
      id_eq]
  have hanti : AntitoneOn (fun q => dslope L 0 q - c * q) (Icc 0 l) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 l)
      (hds.sub (continuous_const.mul continuous_id)).continuousOn
    · intro z hz
      rw [interior_Icc] at hz
      exact (hder z hz.1).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      change deriv (fun q => dslope L 0 q - c * q) z ≤ 0
      rw [(hder z hz.1).deriv]
      have hz' : 0 < z := hz.1
      have hh : (deriv L z * z - L z)/z ^ 2 ≤ c :=
        (div_le_iff₀ (sq_pos_of_pos hz')).mpr (by nlinarith [hd z ⟨hz', hz.2.le⟩])
      nlinarith
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    simp [h0]
  · have hh := hanti (left_mem_Icc.mpr hl) hr hr.1
    simp only [dslope_same, mul_zero, sub_zero, dslope_of_ne L hp.ne',
      slope_def_field, h0, sub_zero] at hh
    have hh' := mul_le_mul_of_nonneg_right hh hp.le
    have hr0 : r ≠ 0 := hp.ne'
    field_simp [hr0] at hh'
    nlinarith

/-- Herbst at the single parameter `λ₀ ≥ 0`, from the entropy inequality on `(0, λ₀]`. -/
theorem centered_exp_le_of_entropy_bound_Ioc
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * X ω)) μ)
    {c l : ℝ} (hl : 0 ≤ l)
    (hent : ∀ r ∈ Ioc 0 l,
      r * (∫ ω, X ω * Real.exp (r * X ω) ∂μ) - mgf X μ r * Real.log (mgf X μ r) ≤
        c * r ^ 2 * mgf X μ r) :
    (∫ ω, Real.exp (l * (X ω - ∫ z, X z ∂μ)) ∂μ) ≤ Real.exp (c * l ^ 2) := by
  have hset : integrableExpSet X μ = univ := by ext q; simp [integrableExpSet, hX]
  have hi (q : ℝ) : q ∈ interior (integrableExpSet X μ) := by simp [hset]
  have hL : Differentiable ℝ (cgf X μ) := fun q => (analyticAt_cgf (hi q)).differentiableAt
  have hd : ∀ q ∈ Ioc 0 l, q * deriv (cgf X μ) q - cgf X μ q ≤ c * q ^ 2 := by
    intro q hq
    rw [deriv_cgf (hi q)]
    have hpos := mgf_pos (hX q)
    have hh : (q * (∫ ω, X ω * Real.exp (q * X ω) ∂μ)) / mgf X μ q ≤
        c * q ^ 2 + Real.log (mgf X μ q) := (div_le_iff₀ hpos).mpr (by nlinarith [hent q hq])
    dsimp only [cgf]
    rw [← mul_div_assoc]
    linarith
  have hb := quadratic_bound_of_logarithmic_derivative_Icc hL cgf_zero hd
    (right_mem_Icc.mpr hl)
  rw [deriv_cgf_zero (hi 0), probReal_univ, div_one] at hb
  have he : (∫ ω, Real.exp (l * (X ω - ∫ z, X z ∂μ)) ∂μ) =
      Real.exp (cgf X μ l - l * (∫ z, X z ∂μ)) := by
    simp_rw [mul_sub, Real.exp_sub]
    rw [integral_div]
    rw [cgf, Real.exp_log (mgf_pos (hX l))]
    rfl
  rw [he]
  apply Real.exp_le_exp.mpr
  linarith

/-- Chernoff with the bounded-range Herbst bound: the centered upper tail. -/
theorem centered_tail_le_of_entropy_bound_Ioc
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : ∀ r : ℝ, Integrable (fun ω => Real.exp (r * X ω)) μ)
    {c l : ℝ} (hl : 0 ≤ l)
    (hent : ∀ r ∈ Ioc 0 l,
      r * (∫ ω, X ω * Real.exp (r * X ω) ∂μ) - mgf X μ r * Real.log (mgf X μ r) ≤
        c * r ^ 2 * mgf X μ r) (u : ℝ) :
    μ.real {ω | u ≤ X ω - ∫ z, X z ∂μ} ≤ Real.exp (-l * u + c * l ^ 2) := by
  have hint : Integrable (fun ω => Real.exp (l * (X ω - ∫ z, X z ∂μ))) μ := by
    have h := (hX l).mul_const (Real.exp (-(l * ∫ z, X z ∂μ)))
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
  have hc := measure_ge_le_exp_mul_mgf (X := fun ω => X ω - ∫ z, X z ∂μ) u hl hint
  have hh := centered_exp_le_of_entropy_bound_Ioc μ X hX hl hent
  calc
    _ ≤ Real.exp (-l * u) * mgf (fun ω => X ω - ∫ z, X z ∂μ) μ l := hc
    _ ≤ Real.exp (-l * u) * Real.exp (c * l ^ 2) :=
      mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

end RicciFlow.Bamler.Structure
