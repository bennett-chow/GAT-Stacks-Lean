/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.ExponentialVolume

/-!
# Conditional entropy volume lower bound

This is the measure-theoretic proposition `prop:volume-mass` in the Bamler
entropy revision, node `ER-VOLUME-conditional-entropy`. The probability and
actual Gaussian exponential density are explicit hypotheses. No heat-kernel
existence or pseudolocality theorem is used or supplied.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RicciFlow.Bamler

variable {α : Type*} [MeasurableSpace α] {Λ ν : Measure α} {f : α → ℝ} {s : Set α}

private theorem gaussian_entropy_normalization (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (m F R : ℝ) :
    m / (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (F - R) =
      m * (4 * Real.pi * Real.exp 1 * τ) ^ ((n : ℝ) / 2) *
        Real.exp ((F - (n : ℝ) / 2) - R) := by
  have ht : 0 < 4 * Real.pi * τ := by positivity
  rw [neg_div, Real.rpow_neg ht.le, div_inv_eq_mul]
  have hbase : 4 * Real.pi * Real.exp 1 * τ = (4 * Real.pi * τ) * Real.exp 1 := by ring
  rw [hbase, Real.mul_rpow ht.le (Real.exp_pos _).le, Real.exp_one_rpow]
  have he : Real.exp (F - R) = Real.exp ((n : ℝ) / 2) *
      Real.exp (F - (n : ℝ) / 2 - R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  ring

/-- Conditional entropy volume bound with the exact Gaussian normalization.
The entropy is the actual mean minus n/2. Infinite reference volume is allowed. -/
theorem ofReal_mass_gaussian_entropy_le_volume [IsProbabilityMeasure ν]
    (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (hfm : Measurable f)
    (hν : ν = Λ.withDensity (fun x => ENNReal.ofReal
      ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f x))))
    (hf : MemLp f 2 ν) (hs : MeasurableSet s) (hm : 0 < ν.real s) :
    ENNReal.ofReal (ν.real s * (4 * Real.pi * Real.exp 1 * τ) ^ ((n : ℝ) / 2) *
      Real.exp (((∫ x, f x ∂ν) - (n : ℝ) / 2) -
        Real.sqrt ((1 - ν.real s) / ν.real s * variance f ν))) ≤ Λ s := by
  have h := ofReal_mass_mul_exp_mean_sub_sqrt_le_measure hfm
    (show 0 < (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) by positivity) hν hf hs hm
  rwa [gaussian_entropy_normalization n hτ] at h

/-- Real-valued version of the conditional entropy volume bound on a finite-volume set. -/
theorem mass_gaussian_entropy_le_volume_real [IsProbabilityMeasure ν]
    (n : ℕ) {τ : ℝ} (hτ : 0 < τ) (hfm : Measurable f)
    (hν : ν = Λ.withDensity (fun x => ENNReal.ofReal
      ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f x))))
    (hf : MemLp f 2 ν) (hs : MeasurableSet s) (hm : 0 < ν.real s)
    (hfinite : Λ s ≠ ⊤) :
    ν.real s * (4 * Real.pi * Real.exp 1 * τ) ^ ((n : ℝ) / 2) *
      Real.exp (((∫ x, f x ∂ν) - (n : ℝ) / 2) -
        Real.sqrt ((1 - ν.real s) / ν.real s * variance f ν)) ≤ Λ.real s := by
  have h := ENNReal.toReal_mono hfinite
    (ofReal_mass_gaussian_entropy_le_volume n hτ hfm hν hf hs hm)
  rwa [ENNReal.toReal_ofReal (by positivity)] at h

end RicciFlow.Bamler
