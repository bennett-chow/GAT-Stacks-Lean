/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.ConditionalMean
import RicciFlow.MeasureTheory.Integral.RealDensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Reference volume from exponential probability density

Jensen on a normalized restriction and the conditional-mean variance bound
control the reference volume of a set of positive probability. The reference
measure can be infinite; the main conclusion uses extended nonnegative reals.
The exponential integrability needed on finite-volume sets is derived from
the actual density identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {s : Set α}

/-- Jensen for the exponential on a positive-mass set,
with both integrability hypotheses explicit. -/
theorem mul_exp_setIntegral_div_le_setIntegral_exp [IsFiniteMeasure μ]
    (hf : IntegrableOn f s μ) (he : IntegrableOn (fun x => Real.exp (f x)) s μ)
    (hm : 0 < μ.real s) :
    μ.real s * Real.exp ((∫ x in s, f x ∂μ) / μ.real s) ≤ ∫ x in s, Real.exp (f x) ∂μ := by
  have hm0 : μ s ≠ 0 := by
    intro h
    simp only [measureReal_def, h, ENNReal.toReal_zero, lt_self_iff_false] at hm
  have h := ConvexOn.map_set_average_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    hm0 (measure_ne_top μ s) (Eventually.of_forall (fun _ => mem_univ _)) hf he
  simp only [setAverage_eq, smul_eq_mul] at h
  have hdiv : Real.exp ((∫ x in s, f x ∂μ) / μ.real s) ≤
      (∫ x in s, Real.exp (f x) ∂μ) / μ.real s := by
    simpa only [div_eq_mul_inv, mul_comm] using h
  simpa only [mul_comm] using (le_div_iff₀ hm).1 hdiv

/-- A global mean and variance give a lower bound for the exponential integral on a set. -/
theorem mul_exp_integral_sub_sqrt_variance_le_setIntegral_exp [IsProbabilityMeasure μ]
    (hf : MemLp f 2 μ) (he : IntegrableOn (fun x => Real.exp (f x)) s μ)
    (hs : MeasurableSet s) (hm : 0 < μ.real s) :
    μ.real s * Real.exp ((∫ x, f x ∂μ) -
      Real.sqrt ((1 - μ.real s) / μ.real s * variance f μ)) ≤
        ∫ x in s, Real.exp (f x) ∂μ := by
  have hmean := abs_setIntegral_div_sub_integral_le_sqrt_variance hf hs hm
  have hlower : (∫ x, f x ∂μ) - Real.sqrt ((1 - μ.real s) / μ.real s * variance f μ) ≤
      (∫ x in s, f x ∂μ) / μ.real s := by linarith [(abs_le.mp hmean).1]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlower) hm.le).trans
    (mul_exp_setIntegral_div_le_setIntegral_exp (hf.integrable (by norm_num)).integrableOn he hm)

end ProbabilityTheory

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {Λ : Measure α} {f : α → ℝ} {s : Set α} {c : ℝ}

private theorem exponential_density_cancel (c x : ℝ) :
    (c * Real.exp (-x)) * Real.exp x = c := by
  rw [mul_assoc, ← Real.exp_add]
  simp

private theorem integrableOn_exp_withDensity_neg (hfm : Measurable f) (hc : 0 ≤ c)
    (hs : MeasurableSet s) (hfinite : Λ s ≠ ⊤) :
    IntegrableOn (fun x => Real.exp (f x)) s
      (Λ.withDensity (fun x => ENNReal.ofReal (c * Real.exp (-f x)))) := by
  rw [IntegrableOn, restrict_withDensity hs, integrable_withDensity_ofReal_iff
    (by fun_prop) (Eventually.of_forall (fun x => mul_nonneg hc (Real.exp_pos _).le))]
  simp only [exponential_density_cancel]
  exact integrableOn_const hfinite

private theorem setIntegral_exp_withDensity_neg (hfm : Measurable f) (hc : 0 ≤ c)
    (hs : MeasurableSet s) :
    (∫ x in s, Real.exp (f x)
      ∂Λ.withDensity (fun x => ENNReal.ofReal (c * Real.exp (-f x)))) = c * Λ.real s := by
  rw [restrict_withDensity hs, integral_withDensity_ofReal (by fun_prop)
    (Eventually.of_forall (fun x => mul_nonneg hc (Real.exp_pos _).le))]
  simp only [exponential_density_cancel, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul]
  ring

/-- An actual exponential probability density gives a reference-volume lower bound.
The reference measure need not be finite or sigma-finite; own-measure L2 finiteness is required. -/
theorem ofReal_mass_mul_exp_mean_sub_sqrt_le_measure
    {ν : Measure α} [IsProbabilityMeasure ν]
    (hfm : Measurable f) (hc : 0 < c)
    (hν : ν = Λ.withDensity (fun x => ENNReal.ofReal (c * Real.exp (-f x))))
    (hf : MemLp f 2 ν) (hs : MeasurableSet s) (hm : 0 < ν.real s) :
    ENNReal.ofReal (ν.real s / c * Real.exp ((∫ x, f x ∂ν) -
      Real.sqrt ((1 - ν.real s) / ν.real s * variance f ν))) ≤ Λ s := by
  by_cases hfinite : Λ s = ⊤
  · simp [hfinite]
  have he : IntegrableOn (fun x => Real.exp (f x)) s ν := by
    rw [hν]
    exact integrableOn_exp_withDensity_neg hfm hc.le hs hfinite
  have hi : (∫ x in s, Real.exp (f x) ∂ν) = c * Λ.real s := by
    rw [hν]
    exact setIntegral_exp_withDensity_neg hfm hc.le hs
  have h := mul_exp_integral_sub_sqrt_variance_le_setIntegral_exp hf he hs hm
  rw [hi] at h
  have hreal : ν.real s / c * Real.exp ((∫ x, f x ∂ν) -
      Real.sqrt ((1 - ν.real s) / ν.real s * variance f ν)) ≤ Λ.real s := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hc).2
    simpa only [mul_comm c] using h
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (ENNReal.ofReal_toReal hfinite)

end MeasureTheory

