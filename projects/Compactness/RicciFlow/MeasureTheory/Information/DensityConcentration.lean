/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Density entropy under concentration

The density entropy is the actual integral of `f * Real.log f` against a fixed
reference measure. Jensen on a measurable set and its complement gives binary
coarse graining; the binary entropy bound then gives concentration divergence.

These are general measure-theoretic facts. The Ricci-flow application must still
construct its canonical densities and prove the concentration hypotheses.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- Jensen's entropy lower bound for a finite reference measure, retaining the
actual density mass. The zero reference measure is included. -/
theorem integral_mul_log_ge_mass [IsFiniteMeasure μ]
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hHf : Integrable (fun x => f x * Real.log (f x)) μ) :
    (∫ x, f x ∂μ) * Real.log ((∫ x, f x ∂μ) / μ.real univ) ≤
      ∫ x, f x * Real.log (f x) ∂μ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  let : NeZero μ := ⟨hμ⟩
  have hm : 0 < μ.real univ := measureReal_univ_pos
  have h := Real.convexOn_mul_log.map_average_le
    Real.continuous_mul_log.continuousOn isClosed_Ici hf0 hf hHf
  simp only [average_eq, smul_eq_mul, ← div_eq_inv_mul] at h
  have h' := mul_le_mul_of_nonneg_left h hm.le
  simpa only [← mul_assoc, mul_div_cancel₀ _ hm.ne',
    mul_div_cancel_left₀ _ hm.ne'] using h'

/-- Density entropy is nonnegative when the reference measure and density both
have mass one. Absolute entropy integrability is explicit. -/
theorem integral_mul_log_nonneg [IsProbabilityMeasure μ]
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hHf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hfm : (∫ x, f x ∂μ) = 1) : 0 ≤ ∫ x, f x * Real.log (f x) ∂μ := by
  simpa only [hfm, probReal_univ, div_one, Real.log_one, mul_zero] using
    integral_mul_log_ge_mass hf0 hf hHf

/-- Binary coarse graining bounds the actual density entropy from below.
Null or full reference sets and zero density values are allowed; the terms
with zero density mass vanish under the canonical real logarithm convention. -/
theorem integral_mul_log_ge_binary [IsProbabilityMeasure μ]
    {s : Set α} (hs : MeasurableSet s) (hf0 : 0 ≤ᵐ[μ] f)
    (hf : Integrable f μ) (hHf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hfm : (∫ x, f x ∂μ) = 1) :
    (∫ x in s, f x ∂μ) * Real.log ((∫ x in s, f x ∂μ) / μ.real s) +
      (1 - ∫ x in s, f x ∂μ) *
        Real.log ((1 - ∫ x in s, f x ∂μ) / (1 - μ.real s)) ≤
      ∫ x, f x * Real.log (f x) ∂μ := by
  have h₁ := integral_mul_log_ge_mass (ae_restrict_of_ae hf0)
    hf.integrableOn hHf.integrableOn (μ := μ.restrict s)
  have h₂ := integral_mul_log_ge_mass (ae_restrict_of_ae hf0)
    hf.integrableOn hHf.integrableOn (μ := μ.restrict sᶜ)
  have hc : (∫ x in sᶜ, f x ∂μ) = 1 - ∫ x in s, f x ∂μ := by
    linarith [integral_add_compl hs hf]
  have h := add_le_add h₁ h₂
  rw [integral_add_compl hs hHf] at h
  simpa only [measureReal_restrict_apply_univ, measureReal_compl hs,
    probReal_univ, hc] using h

private theorem mul_log_div_eq (p m : ℝ) (hm : m ≠ 0) :
    p * Real.log (p / m) = p * Real.log p - p * Real.log m := by
  by_cases hp : p = 0
  · simp [hp]
  rw [Real.log_div hp hm, mul_sub]

/-- Concentrating density mass on a set of small positive reference measure
forces a quantitative entropy cost. The full reference set is allowed. -/
theorem setIntegral_mul_log_inv_measure_sub_log_two_le [IsProbabilityMeasure μ]
    {s : Set α} (hs : MeasurableSet s) (hm0 : 0 < μ.real s)
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hHf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hfm : (∫ x, f x ∂μ) = 1) :
    (∫ x in s, f x ∂μ) * Real.log (μ.real s)⁻¹ - Real.log 2 ≤
      ∫ x, f x * Real.log (f x) ∂μ := by
  have hmle : μ.real s ≤ 1 := by
    simpa only [probReal_univ] using measureReal_mono (μ := μ) (subset_univ s)
  rcases hmle.eq_or_lt with hm1 | hm1
  · simp only [hm1, inv_one, Real.log_one, mul_zero, zero_sub]
    exact (neg_nonpos.mpr (Real.log_nonneg (by norm_num))).trans
      (integral_mul_log_nonneg hf0 hf hHf hfm)
  have hp1 : (∫ x in s, f x ∂μ) ≤ 1 := by
    simpa only [hfm] using setIntegral_le_integral (s := s) hf hf0
  have hbin := integral_mul_log_ge_binary hs hf0 hf hHf hfm
  rw [mul_log_div_eq _ _ hm0.ne', mul_log_div_eq _ _ (sub_pos.mpr hm1).ne'] at hbin
  have hlog : Real.log (1 - μ.real s) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr hm1.le) (by linarith)
  have hneg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1) hlog
  have hb := Real.binEntropy_le_log_two (p := ∫ x in s, f x ∂μ)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] at hb
  simp only [Real.log_inv, mul_neg]
  simp only [Real.negMulLog, neg_mul] at hb
  linarith

/-- If a family of probability densities concentrates on every set in a sequence
whose positive reference measures tend to zero, its density entropy tends to
positive infinity. The sets need not be nested, and the density index is an
arbitrary filter. -/
theorem tendsto_integral_mul_log_atTop_of_set_concentration
    [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    {ρ : ι → α → ℝ} {s : ℕ → Set α}
    (hs : ∀ j, MeasurableSet (s j)) (hm0 : ∀ j, 0 < μ.real (s j))
    (hm : Tendsto (fun j => μ.real (s j)) atTop (𝓝 0))
    (hρ0 : ∀ i, 0 ≤ᵐ[μ] ρ i) (hρ : ∀ i, Integrable (ρ i) μ)
    (hHρ : ∀ i, Integrable (fun x => ρ i x * Real.log (ρ i x)) μ)
    (hρm : ∀ i, (∫ x, ρ i x ∂μ) = 1)
    (hconc : ∀ j, Tendsto (fun i => ∫ x in s j, ρ i x ∂μ) l (𝓝 1)) :
    Tendsto (fun i => ∫ x, ρ i x * Real.log (ρ i x) ∂μ) l atTop := by
  have hm' : Tendsto (fun j => μ.real (s j)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm, Eventually.of_forall hm0⟩
  have hlog := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hm')
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨j, hj1, hjlog⟩ := ((hm.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).and
    (hlog.eventually_ge_atTop (2 * (max b 0 + Real.log 2 + 1)))).exists
  simp only [Function.comp_apply] at hjlog
  filter_upwards [(hconc j).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)] with i hi
  have hb := setIntegral_mul_log_inv_measure_sub_log_two_le
    (hs j) (hm0 j) (hρ0 i) (hρ i) (hHρ i) (hρm i)
  rw [Real.log_inv] at hb
  have hlog0 : 0 ≤ -Real.log (μ.real (s j)) :=
    neg_nonneg.mpr (Real.log_nonpos (hm0 j).le hj1.le)
  have hmul := mul_le_mul_of_nonneg_right hi.le hlog0
  nlinarith [le_max_left b 0]

/-- A gap below an observable's upper bound controls density mass outside a set.
The reference measure need not be finite; normalization belongs to the density. -/
theorem mul_compl_setIntegral_le_moment_defect {s : Set α} {B c : ℝ}
    (hf0 : 0 ≤ᵐ[μ] f) (hf : Integrable f μ)
    (hfg : Integrable (fun x => f x * g x) μ) (hfm : (∫ x, f x ∂μ) = 1)
    (hg : ∀ᵐ x ∂μ, g x ≤ B) (hgap : ∀ᵐ x ∂μ.restrict sᶜ, c ≤ B - g x) :
    c * (∫ x in sᶜ, f x ∂μ) ≤ B - ∫ x, f x * g x ∂μ := by
  have hdi : Integrable (fun x => f x * (B - g x)) μ := by
    simpa only [mul_sub, Pi.sub_apply] using! (hf.mul_const B).sub hfg
  have hd0 : 0 ≤ᵐ[μ] (fun x => f x * (B - g x)) := by
    filter_upwards [hf0, hg] with x hfx hgx
    exact mul_nonneg hfx (sub_nonneg.mpr hgx)
  have hpoint : ∀ᵐ x ∂μ.restrict sᶜ, c * f x ≤ f x * (B - g x) := by
    filter_upwards [ae_restrict_of_ae hf0, hgap] with x hfx hx
    simpa only [mul_comm c] using mul_le_mul_of_nonneg_left hx hfx
  have h := (integral_mono_ae (hf.const_mul c).integrableOn hdi.integrableOn hpoint).trans
    (setIntegral_le_integral hdi hd0)
  rw [integral_const_mul] at h
  have heq : (∫ x, f x * (B - g x) ∂μ) = B - ∫ x, f x * g x ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub (hf.mul_const B) hfg, integral_mul_const, hfm, one_mul]
  rwa [heq] at h

/-- Approaching the maximal expectation of an observable forces concentration
on any measurable set outside which the observable has a fixed positive gap. -/
theorem tendsto_setIntegral_one_of_moment_tendsto
    {ι : Type*} {l : Filter ι} {ρ : ι → α → ℝ} {s : Set α} {B c : ℝ}
    (hs : MeasurableSet s) (hc : 0 < c)
    (hρ0 : ∀ i, 0 ≤ᵐ[μ] ρ i) (hρ : ∀ i, Integrable (ρ i) μ)
    (hρg : ∀ i, Integrable (fun x => ρ i x * g x) μ)
    (hρm : ∀ i, (∫ x, ρ i x ∂μ) = 1)
    (hg : ∀ᵐ x ∂μ, g x ≤ B) (hgap : ∀ᵐ x ∂μ.restrict sᶜ, c ≤ B - g x)
    (hmoment : Tendsto (fun i => ∫ x, ρ i x * g x ∂μ) l (𝓝 B)) :
    Tendsto (fun i => ∫ x in s, ρ i x ∂μ) l (𝓝 1) := by
  have hnonneg (i : ι) : 0 ≤ 1 - ∫ x in s, ρ i x ∂μ := by
    have h := setIntegral_le_integral (s := s) (hρ i) (hρ0 i)
    rw [hρm i] at h
    exact sub_nonneg.mpr h
  have hupper (i : ι) : 1 - (∫ x in s, ρ i x ∂μ) ≤
      (B - ∫ x, ρ i x * g x ∂μ) / c := by
    have h := mul_compl_setIntegral_le_moment_defect (hρ0 i) (hρ i) (hρg i)
      (hρm i) hg hgap
    have hpart := integral_add_compl hs (hρ i)
    rw [hρm i] at hpart
    apply (le_div_iff₀ hc).mpr
    nlinarith
  have hzero : Tendsto (fun i => 1 - ∫ x in s, ρ i x ∂μ) l (𝓝 0) := by
    apply squeeze_zero hnonneg hupper
    simpa only [sub_self, zero_div] using
      ((tendsto_const_nhds (x := B)).sub hmoment).div_const c
  simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

/-- A maximal-moment limit forces entropy divergence when successively smaller
reference sets contain all near-maximizers. The positive gaps may depend on the
set, and no nesting is needed. This supplies the measure-theoretic step in the
periodic-cell entropy argument, without assuming its PDE or cosine identity. -/
theorem tendsto_integral_mul_log_atTop_of_moment_concentration
    [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    {ρ : ι → α → ℝ} {s : ℕ → Set α} {c : ℕ → ℝ} {B : ℝ}
    (hs : ∀ j, MeasurableSet (s j)) (hm0 : ∀ j, 0 < μ.real (s j))
    (hm : Tendsto (fun j => μ.real (s j)) atTop (𝓝 0)) (hc : ∀ j, 0 < c j)
    (hρ0 : ∀ i, 0 ≤ᵐ[μ] ρ i) (hρ : ∀ i, Integrable (ρ i) μ)
    (hHρ : ∀ i, Integrable (fun x => ρ i x * Real.log (ρ i x)) μ)
    (hρg : ∀ i, Integrable (fun x => ρ i x * g x) μ)
    (hρm : ∀ i, (∫ x, ρ i x ∂μ) = 1)
    (hg : ∀ᵐ x ∂μ, g x ≤ B)
    (hgap : ∀ j, ∀ᵐ x ∂μ.restrict (s j)ᶜ, c j ≤ B - g x)
    (hmoment : Tendsto (fun i => ∫ x, ρ i x * g x ∂μ) l (𝓝 B)) :
    Tendsto (fun i => ∫ x, ρ i x * Real.log (ρ i x) ∂μ) l atTop := by
  apply tendsto_integral_mul_log_atTop_of_set_concentration hs hm0 hm hρ0 hρ hHρ hρm
  intro j
  exact tendsto_setIntegral_one_of_moment_tendsto (hs j) (hc j) hρ0 hρ hρg hρm
    hg (hgap j) hmoment

end MeasureTheory
