/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lipschitz
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.MeasureTheory.WassersteinOne.Basic
import RicciFlow.Probability.Kernel.Integral

/-!
# Bounded heat evolution, dual pairing, and dual transport contraction

The distance here is the supremum over bounded Lipschitz tests. Primal-dual
equality is a separate dependency; no primal contraction claim is made.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Function Filter Metric
open scoped ENNReal Topology BoundedContinuousFunction
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Backward transition probabilities evolve a bounded continuous function to a bounded
continuous function. -/
noncomputable def boundedHeat (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) (f : F.Slice s →ᵇ ℝ) : F.Slice t →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => ∫ y, f y ∂F.kernel s t hst x,
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
        (F.continuous_kernelProbability s t hst)⟩
    (2 * ‖f‖) (by
      intro x y
      exact (dist_le_norm_add_norm _ _).trans (by
        have hx := f.norm_integral_le_norm (F.kernel s t hst x)
        have hy := f.norm_integral_le_norm (F.kernel s t hst y)
        exact (add_le_add hx hy).trans_eq (two_mul ‖f‖).symm))
/-- The bounded heat operator preserves Lipschitz constants. -/
theorem lipschitzWith_boundedHeat (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (f : F.Slice s →ᵇ ℝ) {L : NNReal} (hf : LipschitzWith L f) :
    LipschitzWith L (boundedHeat F s t hst f) :=
  F.lipschitzWith_heat s t hst f hf (fun _ => f.integrable _)
/-- The pairing of a bounded evolved function with a conjugate heat flow is conserved. -/
theorem integral_boundedHeat_conjugate (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t) (f : F.Slice s →ᵇ ℝ) :
    (∫ x, boundedHeat F s t hst f x ∂(μ.probability t : Measure (F.Slice t))) =
      ∫ y, f y ∂(μ.probability s : Measure (F.Slice s)) := by
  rw [μ.reproduction s t hst,Measure.integral_kernel_comp]
  · rfl
  · exact f.integrable _
/-- The bounded-test dual Wasserstein distance is nondecreasing along two conjugate heat
flows. Equality with the primal distance is not used. -/
theorem ConjugateHeatFlow.wassersteinOne_le (F : MetricFlow.{u} I) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t) :
    wassersteinOne (μ.probability s) (ν.probability s) ≤
      wassersteinOne (μ.probability t) (ν.probability t) := by
  apply (wassersteinOne_le_iff _ _ _).mpr
  intro f hf
  rw [← integral_boundedHeat_conjugate F μ s t hst f,← integral_boundedHeat_conjugate F ν s t hst f]
  exact ofReal_integral_sub_le_wassersteinOne _ _ (boundedHeat F s t hst f)
    (lipschitzWith_boundedHeat F s t hst f hf)
/-- The bounded-test dual distance of two backward kernels is at most the terminal distance. -/
theorem wassersteinOne_kernel_le_edist (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    wassersteinOne (F.kernelProbability s t hst x) (F.kernelProbability s t hst y) ≤
      edist x y := by
  apply (wassersteinOne_le_iff _ _ _).mpr
  intro f hf
  change ENNReal.ofReal (boundedHeat F s t hst f x - boundedHeat F s t hst f y) ≤ _
  have h := (lipschitzWith_boundedHeat F s t hst f hf) x y
  calc
    _ ≤ edist (boundedHeat F s t hst f x) (boundedHeat F s t hst f y) := by
      rw [edist_dist,Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ edist x y := by simpa using h
end Bamler.MetricFlow
