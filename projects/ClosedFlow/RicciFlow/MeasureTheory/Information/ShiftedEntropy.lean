/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Continuous shifted entropy densities

The continuous entropy transform includes zero density; mass and integrability remain explicit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory
/-- Shifted entropy density, continuous also at density zero. -/
def shiftedEntropyDensity (c C s : ℝ) : ℝ := (C - c) * s - s * Real.log s

theorem continuous_shiftedEntropyDensity (c C : ℝ) :
    Continuous (shiftedEntropyDensity c C) :=
  (continuous_const.mul continuous_id).sub Real.continuous_mul_log

theorem shiftedEntropyDensity_eq (c C f : ℝ) :
    shiftedEntropyDensity c C (Real.exp (-c - f)) =
      (f + C) * Real.exp (-c - f) := by
  simp only [shiftedEntropyDensity, Real.log_exp]
  ring

theorem tendstoLocallyUniformly_shiftedEntropyDensity
    {X : Type*} [TopologicalSpace X] {u : ℕ → X → ℝ} {v : X → ℝ}
    (c C : ℝ) (hconv : TendstoLocallyUniformly u v atTop)
    (hu : ∀ n x, u n x ∈ Icc 0 (Real.exp (C - c))) :
    TendstoLocallyUniformly (fun n x => shiftedEntropyDensity c C (u n x))
      (fun x => shiftedEntropyDensity c C (v x)) atTop := by
  have hv (x : X) : v x ∈ Icc 0 (Real.exp (C - c)) :=
    isClosed_Icc.mem_of_tendsto (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
      (Eventually.of_forall fun n => hu n x)
  have hF : UniformContinuousOn (shiftedEntropyDensity c C)
      (Icc 0 (Real.exp (C - c))) := isCompact_Icc.uniformContinuousOn_of_continuous
    (continuous_shiftedEntropyDensity c C).continuousOn
  exact hF.comp_tendstoLocallyUniformly hconv hv (Eventually.of_forall hu)
end MeasureTheory

namespace MeasureTheory
/-- Removing the shift uses actual mass one and finite entropy. -/
theorem lintegral_shifted_potential_eq {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (u f : Y → ℝ) (C : ℝ)
    (hu : Integrable u μ) (hfu : Integrable (fun x => f x * u x) μ)
    (hmass : (∫ x, u x ∂μ) = 1)
    (hnonneg : ∀ x, 0 ≤ (f x + C) * u x) :
    (∫⁻ x, ENNReal.ofReal ((f x + C) * u x) ∂μ) =
      ENNReal.ofReal ((∫ x, f x * u x ∂μ) + C) := by
  have hint : Integrable (fun x => (f x + C) * u x) μ := by
    simpa only [add_mul, Pi.add_apply] using! hfu.add (hu.const_mul C)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)]
  congr 1
  simp_rw [add_mul]
  rw [integral_add hfu (hu.const_mul C), integral_const_mul, hmass, mul_one]

/-- The shifted real entropy is nonnegative, even when the unshifted entropy is negative. -/
theorem integral_potential_add_nonneg {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) (u f : Y → ℝ) (C : ℝ)
    (hu : Integrable u μ) (hfu : Integrable (fun x => f x * u x) μ)
    (hmass : (∫ x, u x ∂μ) = 1)
    (hnonneg : ∀ x, 0 ≤ (f x + C) * u x) :
    0 ≤ (∫ x, f x * u x ∂μ) + C := by
  have hh := integral_nonneg (μ := μ) (f := fun x => (f x + C) * u x) hnonneg
  simp_rw [add_mul] at hh
  rwa [integral_add hfu (hu.const_mul C), integral_const_mul, hmass, mul_one] at hh
end MeasureTheory
