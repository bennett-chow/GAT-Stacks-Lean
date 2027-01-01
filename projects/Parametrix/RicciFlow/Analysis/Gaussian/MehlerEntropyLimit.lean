/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.Mehler

/-! # Actual Gaussian entropy: continuity and the infinite-time Mehler limit -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mass-corrected entropy for the actual variance-one Gaussian measure.
Its log-Sobolev applications use nonnegative inputs. -/
def gaussianEntropy (h : E → ℝ) : ℝ :=
  (∫ x, h x * Real.log (h x) ∂stdGaussian E) -
    (∫ x, h x ∂stdGaussian E) * Real.log (∫ x, h x ∂stdGaussian E)

private theorem exists_observable_bound {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (B : ℝ) :
    ∃ C : ℝ, ∀ v : ℝ, ‖v‖ ≤ B → ‖Φ v‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-B) B)).exists_bound_of_continuousOn
    hΦ.continuousOn
  refine ⟨C, fun v hv => hC v ?_⟩
  simpa only [Real.norm_eq_abs, abs_le, mem_Icc] using hv

/-- All continuous scalar observables of a bounded Mehler function are
integrable. This includes z*log z at zero. -/
theorem integrable_comp_mehler {h : E → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (t : ℝ) :
    Integrable (fun x => Φ (mehler h t x)) (stdGaussian E) := by
  obtain ⟨C, hC⟩ := exists_observable_bound hΦ B
  exact (integrable_const C).mono'
    (hΦ.comp (continuous_mehler hh hB t)).aestronglyMeasurable
    (Eventually.of_forall fun x => hC _ (norm_mehler_le hB t x))

/-- Continuous scalar observables have continuous Gaussian averages in time,
including at zero. -/
theorem continuous_integral_comp_mehler {h : E → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    Continuous (fun t => ∫ x, Φ (mehler h t x) ∂stdGaussian E) := by
  obtain ⟨C, hC⟩ := exists_observable_bound hΦ B
  apply continuous_of_dominated (bound := fun _ : E => C)
  · intro t
    exact (integrable_comp_mehler hh hB hΦ t).aestronglyMeasurable
  · exact fun t => Eventually.of_forall fun x => hC _ (norm_mehler_le hB t x)
  · exact integrable_const C
  · apply Eventually.of_forall
    intro x
    exact hΦ.comp ((continuous_uncurry_mehler hh hB).comp
      (continuous_id.prodMk continuous_const))

/-- Every continuous observable converges to its value at the Gaussian mean.
Only continuity and a common input bound are needed. -/
theorem tendsto_integral_comp_mehler_atTop {h : E → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    Tendsto (fun t => ∫ x, Φ (mehler h t x) ∂stdGaussian E) atTop
      (𝓝 (Φ (∫ y, h y ∂stdGaussian E))) := by
  obtain ⟨C, hC⟩ := exists_observable_bound hΦ B
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := stdGaussian E)
    (F := fun t x => Φ (mehler h t x))
    (f := fun _ => Φ (∫ y, h y ∂stdGaussian E)) (fun _ : E => C)
    (Eventually.of_forall fun t => (integrable_comp_mehler hh hB hΦ t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x =>
      hC _ (norm_mehler_le hB t x)) (integrable_const C)
    (Eventually.of_forall fun x => hΦ.continuousAt.tendsto.comp (tendsto_mehler_atTop hh hB x))
  simpa using hlim

/-- Gaussian entropy of the actual Mehler evolution is continuous through the
initial time. No positive lower bound is needed for this endpoint statement. -/
theorem continuous_gaussianEntropy_mehler {h : E → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    Continuous (fun t => gaussianEntropy (mehler h t)) := by
  have hmass := continuous_integral_comp_mehler hh hB continuous_id
  exact (continuous_integral_comp_mehler hh hB Real.continuous_mul_log).sub
    (Real.continuous_mul_log.comp hmass)

/-- The mass-corrected Gaussian entropy tends to zero at infinite Mehler time,
for the explicitly defined operator and actual Gaussian measure. -/
theorem tendsto_gaussianEntropy_mehler_atTop {h : E → ℝ} (hh : Continuous h)
    {B : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) :
    Tendsto (fun t => gaussianEntropy (mehler h t)) atTop (𝓝 0) := by
  have hm := tendsto_integral_comp_mehler_atTop hh hB continuous_id
  have he := tendsto_integral_comp_mehler_atTop hh hB Real.continuous_mul_log
  have hc := Real.continuous_mul_log.continuousAt.tendsto.comp hm
  simpa only [gaussianEntropy, Function.comp_def, id_eq, sub_self] using he.sub hc

end RicciFlow.Analysis.Gaussian
