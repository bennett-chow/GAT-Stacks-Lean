/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.LinearGaussianDefect
import RicciFlow.Probability.CharacteristicFunctionDerivative
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian convergence from Fourier--Stein defects

A uniform defect on the unit frequency segment controls the characteristic
function at its endpoint. On varying probability sources, pointwise decay
of these defects gives weak convergence of the actual coordinate laws to
the centered Gaussian of covariance 2 Id. No limiting physical metric or
uniform second moment is assumed. Geometric producers of the defects are
separate dependencies.
-/

noncomputable section
open MeasureTheory Complex Set
namespace MeasureTheory
/-- A Fourier--Stein defect controls the characteristic function at frequency one. -/
theorem norm_charFun_one_sub_gaussian_le_of_stein_defect
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Integrable id μ)
    {a ε : ℝ} (ha : 0 ≤ a)
    (hb : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖∫ x, ((x : ℂ) - (2 * a * s : ℝ) * I) *
        exp ((s : ℂ) * x * I) ∂μ‖ ≤ ε) :
    ‖charFun μ 1 - (Real.exp (-a) : ℂ)‖ ≤ ε := by
  have hode (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
      ‖(I * ∫ x, (x : ℂ) * exp ((s : ℂ) * x * I) ∂μ) +
        (2 * a * s) • charFun μ s‖ ≤ ε := by
    have hnorm (x : ℝ) : ‖exp ((s : ℂ) * x * I)‖ = 1 := by
      simpa only [ofReal_mul] using norm_exp_ofReal_mul_I (s * x)
    have he : Integrable (fun x : ℝ => exp ((s : ℂ) * x * I)) μ := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      exact Filter.Eventually.of_forall fun x => (hnorm x).le
    have hxe : Integrable (fun x : ℝ => (x : ℂ) * exp ((s : ℂ) * x * I)) μ :=
      h.ofReal.mul_bdd (by fun_prop) (Filter.Eventually.of_forall fun x => (hnorm x).le)
    have hid : (I * ∫ x, (x : ℂ) * exp ((s : ℂ) * x * I) ∂μ) +
        (2 * a * s) • charFun μ s =
        I * ∫ x, ((x : ℂ) - (2 * a * s : ℝ) * I) *
          exp ((s : ℂ) * x * I) ∂μ := by
      simp_rw [sub_mul]
      rw [integral_sub hxe (he.const_mul _), integral_const_mul, charFun_apply_real]
      simp only [real_smul, ofReal_mul, ofReal_ofNat]
      ring_nf
      simp only [I_sq]
      ring_nf
      congr 2
      apply integral_congr_ae
      filter_upwards [] with x
      congr 1
      congr 1
      ring
    rw [hid, norm_mul, norm_I, one_mul]
    exact hb s hs
  have hh := ODE.norm_sub_exp_neg_smul_le_of_linear_defect ha
    (fun s _ => (hasDerivAt_charFun_of_integrable h s).hasDerivWithinAt) hode
  simpa using hh
end MeasureTheory
noncomputable section
open MeasureTheory Complex Set
open scoped RealInnerProductSpace
namespace MeasureTheory
/-- Projection defects on an actual source control the pushforward characteristic function. -/
theorem norm_charFun_map_sub_gaussian_le_of_stein_defect
    {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → E}
    (hY : AEMeasurable Y μ) (t : E)
    (h : Integrable (fun x => ⟪Y x, t⟫) μ)
    {a ε : ℝ} (ha : 0 ≤ a)
    (hb : ∀ s ∈ Ico (0 : ℝ) 1,
      ‖∫ x, ((⟪Y x, t⟫ : ℂ) - (2 * a * s : ℝ) * I) *
        exp ((s : ℂ) * ⟪Y x, t⟫ * I) ∂μ‖ ≤ ε) :
    ‖charFun (μ.map Y) t - (Real.exp (-a) : ℂ)‖ ≤ ε := by
  have hproj : AEMeasurable (fun x => ⟪Y x, t⟫) μ :=
    (continuous_id.inner continuous_const).measurable.comp_aemeasurable hY
  have hint : Integrable id (μ.map (fun x => ⟪Y x, t⟫)) :=
    (integrable_map_measure (by fun_prop) hproj).2 h
  rw [charFun_map_eq_charFun_map_inner_one hY t]
  apply norm_charFun_one_sub_gaussian_le_of_stein_defect hint ha
  intro s hs
  rw [integral_map hproj (by fun_prop)]
  exact hb s hs
end MeasureTheory
noncomputable section
open MeasureTheory Complex
namespace ProbabilityTheory
/-- Scaling the standard Gaussian by sqrt(2) gives characteristic function exp(-|t|^2). -/
theorem charFun_map_sqrt_two_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (t : E) :
    charFun ((stdGaussian E).map (fun x => Real.sqrt 2 • x)) t =
      (Real.exp (-‖t‖ ^ 2) : ℂ) := by
  rw [charFun_map_smul, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), ← ofReal_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ofReal_exp]
  congr 1
  push_cast
  ring
end ProbabilityTheory
noncomputable section
open MeasureTheory Complex Set Filter
open scoped RealInnerProductSpace Topology
namespace MeasureTheory
/-- Vanishing Fourier--Stein defects imply weak Gaussian convergence of coordinate laws. -/
theorem tendsto_map_gaussian_of_stein_defects
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ℕ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Y : (i : ℕ) → Ω i → E} (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hfirst : ∀ i t, Integrable (fun x => ⟪Y i x, t⟫) (P i))
    {ε : ℕ → E → ℝ}
    (hε : ∀ t, Tendsto (fun i => ε i t) atTop (𝓝 0))
    (hdefect : ∀ i t s, s ∈ Ico (0 : ℝ) 1 →
      ‖∫ x, ((⟪Y i x, t⟫ : ℂ) - (2 * ‖t‖ ^ 2 * s : ℝ) * I) *
        exp ((s : ℂ) * ⟪Y i x, t⟫ * I) ∂P i‖ ≤ ε i t) :
    Tendsto (β := ProbabilityMeasure E)
      (fun i => (⟨(P i).map (Y i), inferInstance⟩ : ProbabilityMeasure E)) atTop
      (𝓝 (⟨(ProbabilityTheory.stdGaussian E).map (fun x => Real.sqrt 2 • x),
        inferInstance⟩ : ProbabilityMeasure E)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto (fun i => charFun ((P i).map (Y i)) t) atTop
    (𝓝 (charFun ((ProbabilityTheory.stdGaussian E).map (fun x => Real.sqrt 2 • x)) t))
  rw [ProbabilityTheory.charFun_map_sqrt_two_stdGaussian,
    tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hε t)
    (fun _ => norm_nonneg _)
    (fun i => norm_charFun_map_sub_gaussian_le_of_stein_defect (hY i) t
      (hfirst i t) (sq_nonneg _) (hdefect i t))
end MeasureTheory
