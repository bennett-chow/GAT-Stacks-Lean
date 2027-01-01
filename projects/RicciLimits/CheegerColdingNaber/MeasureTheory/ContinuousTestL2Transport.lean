/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Exact canonical L2 norms of continuous tests under weak probability convergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction RealInnerProductSpace
namespace MeasureTheory

/-- The canonical L2 norm of a continuous real function is its actual square integral. -/
theorem norm_sq_continuous_toLp_eq_integral
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (T : C(X, ℝ)) :
    ‖ContinuousMap.toLp 2 μ ℝ T‖ ^ 2 = ∫ x, T x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) T] with x hx
  simp only [hx, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq,
    Real.norm_eq_abs, sq_abs]

/-- Weak convergence of pushed probabilities gives strong convergence of the
norms of every fixed continuous ambient test on the varying source spaces. -/
theorem tendsto_norm_continuous_toLp_comp_of_probability_map
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μ i).map (e i)) atTop (𝓝 ν)) (T : C(Z, ℝ)) :
    Tendsto (fun i => ‖ContinuousMap.toLp 2 (μ i : Measure (X i)) ℝ (T.comp (e i))‖)
      atTop (𝓝 ‖ContinuousMap.toLp 2 (ν : Measure Z) ℝ T‖) := by
  let B : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun z => T z ^ 2,
    T.continuous.pow 2⟩
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ B
  have heq (i : ℕ) : (∫ z, B z ∂((μ i).map (e i) : Measure Z)) =
      ‖ContinuousMap.toLp 2 (μ i : Measure (X i)) ℝ (T.comp (e i))‖ ^ 2 := by
    calc
      _ = ∫ x, B (e i x) ∂(μ i : Measure (X i)) :=
        integral_map (e i).continuous.measurable.aemeasurable
          B.continuous.measurable.aestronglyMeasurable
      _ = _ := (norm_sq_continuous_toLp_eq_integral _ (T.comp (e i))).symm
  have heqν : (∫ z, B z ∂(ν : Measure Z)) =
      ‖ContinuousMap.toLp 2 (ν : Measure Z) ℝ T‖ ^ 2 :=
    (norm_sq_continuous_toLp_eq_integral (ν : Measure Z) T).symm
  simp only [heq, heqν] at hconv
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hconv.sqrt
end MeasureTheory
