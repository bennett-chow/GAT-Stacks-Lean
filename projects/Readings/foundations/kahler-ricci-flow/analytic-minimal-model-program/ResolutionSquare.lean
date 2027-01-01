/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionWeight
import RicciFlow.Analysis.Elliptic.ResolutionBound
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The initial moment in the solution volume -/

open Real

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {σ μ : Measure X} [IsFiniteMeasure σ]
  {f z : X → ℝ} {a ε E L : ℝ}

/-- Measure change is made before applying either integral bound. -/
theorem square_of_exp_power (hf : Continuous f) (pos : ∀ x, 0 < f x)
    (hz : Continuous z) (nz : ∀ x, 0 ≤ z x) (ha : 0 < a) (he : 0 < ε)
    (vol : μ = σ.withDensity fun x => ENNReal.ofReal (f x))
    (alpha : (∫ x, exp (a * z x) ∂σ) ≤ E) (power : (∫ x, f x ^ (1 + ε) ∂σ) ≤ L) :
    (∫ x, z x ^ 2 ∂μ) ≤ 2 / min (a / 2) (ε * (a / 2)) ^ 2 * (E + L) := by
  rw [vol, integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pos _).le, smul_eq_mul]
  let C := 2 / min (a / 2) (ε * (a / 2)) ^ 2
  have ci {g : X → ℝ} (hg : Continuous g) : Integrable g σ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i₁ : Integrable (fun x => exp (a * z x)) σ :=
    ci (Real.continuous_exp.comp (continuous_const.mul hz))
  have i₂ : Integrable (fun x => f x ^ (1 + ε)) σ :=
    ci ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 + ε)).comp hf)
  calc
    _ ≤ ∫ x, C * (exp (a * z x) + f x ^ (1 + ε)) ∂σ :=
      integral_mono (ci (hf.mul (hz.pow 2))) ((i₁.add i₂).const_mul C)
        fun x => weighted_square ha he (nz x) (pos x)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add i₁ i₂]
      exact mul_le_mul_of_nonneg_left (add_le_add alpha power) (by unfold C; positivity)

variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {D G w : X → ℝ} {q S A : ℝ}

/-- An estimate with no unknown moments in the solution volume.
The fixed-volume exponential integral is that of 1 − w. -/
theorem HasScalarEnergy.prescribed_bound (h : HasScalarEnergy μ (fun x => 1 - w x) D G q S)
    (hs : 1 ≤ S) (hq : 1 < q) (hA : 0 ≤ A) (lap : ∀ x, -A ≤ D x)
    (hf : Continuous f) (pos : ∀ x, 0 < f x) (ha : 0 < a) (he : 0 < ε)
    (vol : μ = σ.withDensity fun x => ENNReal.ofReal (f x))
    (alpha : (∫ x, exp (a * (1 - w x)) ∂σ) ≤ E) (power : (∫ x, f x ^ (1 + ε) ∂σ) ≤ L)
    (x : X) :
    |w x| ≤ exp (powerRemainder (S * (A + 1)) q 0) *
      √(2 / min (a / 2) (ε * (a / 2)) ^ 2 * (E + L)) - 1 :=
  h.normalized_potential hs hq hA lap
    (square_of_exp_power hf pos h.continuous (fun y => zero_le_one.trans (h.lower y))
      ha he vol alpha power) x

end MeasureTheory
