/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.UniformGaussianTails
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Ordered tails for a signed density with a Gaussian envelope

Polynomial ball growth and a uniform total-volume bound turn a Gaussian plus
square-root-time envelope into the ordered tail conclusion. The radius factor
is selected before the small time cap, uniformly in the varying measures.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Integration
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Signed measurable densities bounded by a normalized Gaussian plus a uniform
square-root error have small absolute tails in the required quantifier order. -/
theorem ordered_tails_of_gaussian_envelope
    (μ : ℝ → Measure X) (f : ℝ → X → ℝ) (p : X) (n : ℕ)
    {T C V B c : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hB : 0 ≤ B) (hc : 0 < c)
    (hfinite : ∀ τ ∈ Ioc (0 : ℝ) T, IsFiniteMeasure (μ τ))
    (hvol : ∀ τ ∈ Ioc (0 : ℝ) T, (μ τ univ).toReal ≤ V)
    (hball : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ r : ℝ, 0 < r →
      μ τ (Metric.ball p r) ≤ ENNReal.ofReal (C * r ^ n))
    (hmeas : ∀ τ ∈ Ioc (0 : ℝ) T, AEStronglyMeasurable (f τ) (μ τ))
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) T, ∀ x,
      |f τ x| ≤ B * τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ)) +
        B * Real.sqrt τ) :
    ∀ ε > 0, ∃ A > 0, ∃ δ > 0, ∀ τ ∈ Ioc (0 : ℝ) (min δ T),
      Integrable (f τ) (μ τ) ∧
        (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ, |f τ x| ∂μ τ) ≤ ε := by
  intro ε hε
  have hB1 : 0 < B + 1 := by positivity
  have hV1 : 0 < V + 1 := by positivity
  obtain ⟨A, hA, ht⟩ := uniform_rescaled_gaussian_tails (X := X) (D := 0) n T hC (by norm_num)
    hc (ε / (2 * (B + 1))) (by positivity)
  let q := ε / (2 * (B + 1) * (V + 1))
  have hq : 0 < q := by dsimp only [q]; positivity
  refine ⟨A, hA, q ^ 2, sq_pos_of_pos hq, ?_⟩
  intro τ hτ
  have hτT : τ ∈ Ioc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  let : IsFiniteMeasure (μ τ) := hfinite τ hτT
  have hgauss := ht μ p (by
    intro u hu r hr
    simpa only [zero_mul, Real.exp_zero, mul_one] using hball u hu r hr) A le_rfl τ hτT
  let G (x : X) := τ ^ (-(n : ℝ) / 2) * Real.exp (-dist p x ^ 2 / (c * τ))
  have hGi : Integrable G (μ τ) := hgauss.1
  have henv : Integrable (fun x => B * G x + B * Real.sqrt τ) (μ τ) :=
    (hGi.const_mul B).add (integrable_const _)
  have hf : Integrable (f τ) (μ τ) := henv.mono' (hmeas τ hτT) (by
    filter_upwards with x
    simpa only [Real.norm_eq_abs, G, mul_assoc] using hbound τ hτT x)
  have hroot : Real.sqrt τ ≤ q :=
    (Real.sqrt_le_iff).mpr ⟨hq.le, hτ.2.trans (min_le_left _ _)⟩
  have herr : B * Real.sqrt τ * V ≤ ε / 2 := by
    calc
      B * Real.sqrt τ * V ≤ (B + 1) * q * (V + 1) := by gcongr <;> linarith
      _ = ε / 2 := by dsimp only [q]; field_simp
  have hmain : B * (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ, G x ∂μ τ) ≤ ε / 2 := by
    calc
      _ ≤ (B + 1) * (ε / (2 * (B + 1))) :=
        mul_le_mul (by linarith) hgauss.2.2.le hgauss.2.1 hB1.le
      _ = ε / 2 := by field_simp
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ, B * G x + B * Real.sqrt τ ∂μ τ := by
      apply integral_mono hf.abs.integrableOn henv.integrableOn
      intro x
      simpa only [G, mul_assoc] using hbound τ hτT x
    _ = B * (∫ x in (Metric.ball p (A * Real.sqrt τ))ᶜ, G x ∂μ τ) +
        (μ τ ((Metric.ball p (A * Real.sqrt τ))ᶜ)).toReal * (B * Real.sqrt τ) := by
      rw [integral_add (hGi.const_mul B).integrableOn (integrable_const _), integral_const_mul]
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    _ ≤ ε / 2 + B * Real.sqrt τ * V := by
      apply add_le_add hmain
      calc
        _ ≤ V * (B * Real.sqrt τ) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB (Real.sqrt_nonneg _))
          exact (ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono (subset_univ _))).trans (hvol τ hτT)
        _ = _ := by ring
    _ ≤ ε := by linarith

end RicciFlow.Analysis.Integration
