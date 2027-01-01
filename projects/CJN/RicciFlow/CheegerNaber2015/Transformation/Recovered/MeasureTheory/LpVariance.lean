/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Integration.L2Convergence
import Mathlib.Probability.Moments.Variance

/-! Measure domination and variance continuity for actual L2 convergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- Convergence to zero in an Lp seminorm survives domination by a finite
multiple of the original measure. -/
theorem MeasureTheory.tendsto_eLpNorm_zero_of_measure_le_smul
    {α ι F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ ν : Measure α} {c p : ℝ≥0∞} {l : Filter ι} {f : ι → α → F}
    (hc : c ≠ ⊤) (hν : ν ≤ c • μ)
    (hf : Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) p ν) l (𝓝 0) := by
  have hC : c ^ (1 / p).toReal ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  have hlim := ENNReal.Tendsto.const_mul hf (Or.inr hC)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
  intro i
  exact eLpNorm_le_of_measure_le_smul hν

/-- Normalized squared deviations from the actual means converge under L2
convergence for a probability measure. -/
theorem MeasureTheory.tendsto_integral_variance_of_eLpNorm_two
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : ℕ → α → ℝ} {u : α → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (f n x - ∫ y, f n y ∂μ) ^ 2 ∂μ) atTop
      (𝓝 (∫ x, (u x - ∫ y, u y ∂μ) ^ 2 ∂μ)) := by
  have hmean : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
    simpa only [mul_one] using
      DifferentialGeometry.Analysis.Integration.tendsto_integral_mul_of_eLpNorm_two
        hf hu (memLp_const (1 : ℝ)) hlim
  have hsq := DifferentialGeometry.Analysis.Integration.tendsto_integral_sq_of_eLpNorm_two
    hf hu hlim
  have heq {v : α → ℝ} (hv : MemLp v 2 μ) :
      (∫ x, (v x - ∫ y, v y ∂μ) ^ 2 ∂μ) = (∫ x, v x ^ 2 ∂μ) - (∫ x, v x ∂μ) ^ 2 := by
    rw [← ProbabilityTheory.variance_eq_integral hv.aemeasurable,
      ProbabilityTheory.variance_eq_sub hv]
    rfl
  simp_rw [heq hu, heq (hf _)]
  exact hsq.sub (hmean.pow 2)
