/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerEntropyLimit

/-! # Bounded pointwise limits of actual Gaussian entropy -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- Uniformly bounded measurable inputs that converge pointwise have convergent
mass-corrected Gaussian entropies. Zero values are allowed. -/
theorem tendsto_gaussianEntropy_of_uniform_bound {F : ℕ → E → ℝ} {f : E → ℝ}
    {B : ℝ} (hFm : ∀ n, AEStronglyMeasurable (F n) (stdGaussian E))
    (hB : ∀ n x, ‖F n x‖ ≤ B)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => gaussianEntropy (F n)) atTop (𝓝 (gaussianEntropy f)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).exists_bound_of_continuousOn
    Real.continuous_mul_log.continuousOn
  have hm := tendsto_integral_of_dominated_convergence (fun _ : E => B)
    hFm (integrable_const B) (fun n => Eventually.of_forall (hB n))
    (Eventually.of_forall hlim)
  have he := tendsto_integral_of_dominated_convergence (fun _ : E => C)
    (fun n => Real.continuous_mul_log.comp_aestronglyMeasurable (hFm n))
    (integrable_const C)
    (fun n => Eventually.of_forall fun x => hC (F n x) (by
      simpa only [Real.norm_eq_abs, abs_le, mem_Icc] using hB n x))
    (Eventually.of_forall fun x => Real.continuous_mul_log.continuousAt.tendsto.comp (hlim x))
  have hc := Real.continuous_mul_log.continuousAt.tendsto.comp hm
  exact he.sub hc

end RicciFlow.Analysis.Gaussian
