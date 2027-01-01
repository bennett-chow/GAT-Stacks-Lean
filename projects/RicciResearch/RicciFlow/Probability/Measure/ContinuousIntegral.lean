/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
/-!
# Joint continuity of probability integrals

Weak variation of the probability measure and uniform variation of a
bounded continuous real test function give a jointly continuous pairing.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace MeasureTheory.ProbabilityMeasure
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Integration is jointly continuous for weak probability convergence
and the uniform norm on bounded continuous real functions. -/
theorem continuous_integral_joint : Continuous
    (fun p : ProbabilityMeasure X × (X →ᵇ ℝ) => ∫ x, p.2 x ∂p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hsmall : Tendsto
      (fun q : ProbabilityMeasure X × (X →ᵇ ℝ) => ∫ x, (q.2 - p.2) x ∂q.1)
      (𝓝 p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (g := fun q : ProbabilityMeasure X × (X →ᵇ ℝ) => ‖q.2 - p.2‖)
      (fun _ => norm_nonneg _)
      (fun q : ProbabilityMeasure X × (X →ᵇ ℝ) =>
        (q.2 - p.2).norm_integral_le_norm (q.1 : Measure X))
    simpa only [ContinuousAt, Pi.sub_apply, sub_self, norm_zero] using!
      ((continuous_snd.sub continuous_const).norm.continuousAt :
        ContinuousAt (fun q : ProbabilityMeasure X × (X →ᵇ ℝ) => ‖q.2 - p.2‖) p)
  have hf : Tendsto
      (fun q : ProbabilityMeasure X × (X →ᵇ ℝ) => ∫ x, p.2 x ∂q.1)
      (𝓝 p) (𝓝 (∫ x, p.2 x ∂p.1)) :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction p.2).comp
      continuous_fst).continuousAt
  have hsum := hsmall.add hf
  simp only [zero_add] at hsum
  apply hsum.congr'
  exact Eventually.of_forall (fun q => by
    change (∫ x, q.2 x - p.2 x ∂q.1) + (∫ x, p.2 x ∂q.1) = ∫ x, q.2 x ∂q.1
    rw [integral_sub (q.2.integrable _) (p.2.integrable _)]
    exact sub_add_cancel _ _)

end MeasureTheory.ProbabilityMeasure
