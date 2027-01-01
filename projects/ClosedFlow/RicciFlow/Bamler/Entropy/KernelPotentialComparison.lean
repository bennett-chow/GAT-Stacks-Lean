/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashBasepoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Potential and cross-pole mean bounds from normalized kernel powers -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The logarithmic potential can be expressed with a dimensionless kernel
at any positive time scale, retaining its exact normalization. -/
theorem kernelPotential_eq_normalized_log
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T Δ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b)
    (hΔ : 0 < Δ) (p x : M) :
    kernelPotential g K s T p x =
      -Real.log (Δ ^ ((Module.finrank ℝ E : ℝ) / 2) * K p T x s) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((T - s) / Δ)) := by
  unfold kernelPotential
  rw [Real.log_mul (Real.rpow_pos_of_pos hΔ _).ne'
      (hK.positive s T has hsT hTb p x).ne', Real.log_rpow hΔ,
    show 4 * Real.pi * ((T - s) / Δ) = (4 * Real.pi * (T - s)) / Δ by ring,
    Real.log_div (by positivity) hΔ.ne']
  ring

/-- A normalized power comparison bounds the first potential by the second
potential. Only the second terminal-gap budget occurs in the additive term. -/
theorem kernelPotential_le_of_normalized_kernel_power
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s r T₀ T₁ C l : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s < r)
    (hr₀ : r ≤ T₀) (hr₁ : r ≤ T₁) (h₀b : T₀ ≤ b) (h₁b : T₁ ≤ b)
    (hC : 0 < C) (hl : 0 < l) (L₁ : ℝ≥0) (hL₁ : T₁ - r ≤ L₁ * (r - s))
    (p q x : M)
    (hpow : (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K q T₁ x s ≤
      C * ((r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K p T₀ x s) ^ l) :
    kernelPotential g K s T₀ p x ≤
      (kernelPotential g K s T₁ q x + Real.log C +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L₁))) / l := by
  let n : ℝ := Module.finrank ℝ E
  let Δ := r - s
  have hΔ : 0 < Δ := sub_pos.mpr hsr
  have hk₀ : 0 < Δ ^ (n / 2) * K p T₀ x s :=
    mul_pos (Real.rpow_pos_of_pos hΔ _) (hK.positive s T₀ has (hsr.trans_le hr₀) h₀b p x)
  have hk₁ : 0 < Δ ^ (n / 2) * K q T₁ x s :=
    mul_pos (Real.rpow_pos_of_pos hΔ _) (hK.positive s T₁ has (hsr.trans_le hr₁) h₁b q x)
  have hlog := Real.log_le_log hk₁ hpow
  rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hk₀ _).ne', Real.log_rpow hk₀] at hlog
  have hratio₀ : 1 ≤ (T₀ - s) / Δ :=
    (one_le_div hΔ).mpr (by dsimp only [Δ]; linarith only [hr₀])
  have hratio₁ : (T₁ - s) / Δ ≤ 1 + L₁ :=
    (div_le_iff₀ hΔ).mpr (by dsimp only [Δ]; nlinarith only [hL₁])
  have hp : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hb₀ : 0 ≤ n / 2 * Real.log (4 * Real.pi * ((T₀ - s) / Δ)) := by
    apply mul_nonneg (by dsimp only [n]; positivity) (Real.log_nonneg _)
    have hh := mul_le_mul_of_nonneg_left hratio₀ hp.le
    nlinarith only [hh, Real.pi_gt_three]
  have hb₁ : n / 2 * Real.log (4 * Real.pi * ((T₁ - s) / Δ)) ≤
      n / 2 * Real.log (4 * Real.pi * (1 + L₁)) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log
      (mul_pos hp (div_pos (sub_pos.mpr (hsr.trans_le hr₁)) hΔ))
      (mul_le_mul_of_nonneg_left hratio₁ hp.le)) (by dsimp only [n]; positivity)
  rw [kernelPotential_eq_normalized_log hK has (hsr.trans_le hr₀) h₀b hΔ,
    kernelPotential_eq_normalized_log hK has (hsr.trans_le hr₁) h₁b hΔ]
  apply (le_div_iff₀ hl).mpr
  change (-Real.log (Δ ^ (n / 2) * K p T₀ x s) - _) * l ≤ _
  nlinarith only [hlog, hb₁, mul_nonneg hl.le hb₀]

/-- Integrating the power-comparison potential bound against the second
pole gives a cross-pole mean controlled by its actual Nash entropy. -/
theorem integral_kernelPotential_le_of_normalized_kernel_power
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s r T₀ T₁ C l : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsr : s < r)
    (hr₀ : r ≤ T₀) (hr₁ : r ≤ T₁) (h₀b : T₀ ≤ b) (h₁b : T₁ ≤ b)
    (hC : 0 < C) (hl : 0 < l) (L₁ : ℝ≥0) (hL₁ : T₁ - r ≤ L₁ * (r - s))
    (p q : M)
    (hpow : ∀ x, (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K q T₁ x s ≤
      C * ((r - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K p T₀ x s) ^ l) :
    (∫ x, kernelPotential g K s T₀ p x ∂conjugateKernelMeasure g K T₁ q s) ≤
      (pointedNashEntropy g K s T₁ q + (Module.finrank ℝ E : ℝ) / 2 + Real.log C +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L₁))) / l := by
  let ν := conjugateKernelMeasure g K T₁ q s
  let := hK.isProbabilityMeasure_conjugate has (hsr.trans_le hr₁).le h₁b q
  have hi₀ : Integrable (kernelPotential g K s T₀ p) ν := by
    have hc := (kernelPotential_contMDiff hK has (hsr.trans_le hr₀) h₀b p).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₁ : Integrable (kernelPotential g K s T₁ q) ν := by
    have hc := (kernelPotential_contMDiff hK has (hsr.trans_le hr₁) h₁b q).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_mono hi₀
    (((hi₁.add (integrable_const (Real.log C))).add (integrable_const
      ((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (1 + L₁))))).div_const l)
    (fun x => kernelPotential_le_of_normalized_kernel_power hK has hsr hr₀ hr₁ h₀b h₁b
      hC hl L₁ hL₁ p q x (hpow x))
  simp only [Pi.add_apply] at hh
  erw [integral_div, integral_add (hi₁.add (integrable_const _)) (integrable_const _),
    integral_add hi₁ (integrable_const _)] at hh
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hh
  have hN := pointedNashEntropy_eq_integral_potential hK has (hsr.trans_le hr₁) h₁b q
  have he : (∫ x, kernelPotential g K s T₁ q x ∂ν) =
      pointedNashEntropy g K s T₁ q + (Module.finrank ℝ E : ℝ) / 2 := by
    linarith only [hN]
  rwa [he] at hh

end RicciFlow.Bamler.Entropy
