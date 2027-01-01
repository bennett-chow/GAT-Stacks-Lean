/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.QuadraticIntegral

/-!
# Exact Gaussian bump moments
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal ContDiff

namespace ProbabilityTheory

/-- Exact Gaussian integral of a Gaussian bump, including zero concentration. -/
theorem integral_gaussianBump (m c : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    (∫ z, Real.exp (-β * (z-c)^2) ∂gaussianReal m 1) =
      (Real.sqrt (1+2*β))⁻¹ * Real.exp (-β * (c-m)^2/(1+2*β)) := by
  have he (z : ℝ) : -β*(z-c)^2 = -β*z^2+(2*β*c)*z+(-β*c^2) := by ring
  simp_rw [he]
  rw [integral_exp_quadratic_gaussianReal m 1 (by simp; linarith)]
  simp only [NNReal.coe_one, mul_one, one_mul]
  have hd : 1-2*(-β) = 1+2*β := by ring
  rw [hd]
  congr 2
  have hn : 1+2*β ≠ 0 := by positivity
  field_simp
  ring

/-- Genuine integrability of a Gaussian bump under any variance-one normal law. -/
theorem integrable_gaussianBump (m c : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun z => Real.exp (-β*(z-c)^2)) (gaussianReal m 1) := by
  have he : (fun z : ℝ => Real.exp (-β*(z-c)^2)) =
      (fun z => Real.exp (-β*z^2+(2*β*c)*z+(-β*c^2))) := by
    funext z; congr 1; ring
  rw [he]
  exact integrable_exp_quadratic_gaussianReal m 1 (by simp; linarith) _ _

/-- Exact log of the strictly positive Gaussian bump mean. -/
theorem log_integral_gaussianBump (m c : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Real.log (∫ z, Real.exp (-β*(z-c)^2) ∂gaussianReal m 1) =
      -Real.log (1+2*β)/2 - β*(c-m)^2/(1+2*β) := by
  rw [integral_gaussianBump _ _ hβ, Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

end ProbabilityTheory
