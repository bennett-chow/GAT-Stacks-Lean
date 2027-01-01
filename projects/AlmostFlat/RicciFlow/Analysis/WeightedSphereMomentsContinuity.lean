/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import RicciFlow.Analysis.WeightedSphereMoments

/-!
# Continuous dependence of weighted sphere moments

Integration against a finite measure on a compact space is a continuous linear
map on continuous functions with their usual uniform topology. This gives joint
continuity of the mass, vector moment, and explicit minimizer of a positively
weighted, nonconstant unit-vector map.

The topology in this file is the existing topology on `ContinuousMap`; no
smooth mapping-space topology or geometric parameter-dependence result is asserted.
-/

open MeasureTheory

namespace ContinuousMap

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopologyEither X V]

/-- Integration on continuous functions over a compact finite-measure space,
as a continuous linear map for the uniform topology. -/
noncomputable def integralCLM (μ : Measure X) [IsFiniteMeasure μ] : C(X, V) →L[ℝ] V :=
  L1.integralCLM.comp (toLp 1 μ ℝ)

/-- The continuous linear integration operator evaluates to the Bochner integral. -/
@[simp]
theorem integralCLM_apply (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, V)) :
    integralCLM μ f = ∫ x, f x ∂μ := by
  change L1.integralCLM (toLp 1 μ ℝ f) = _
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (coeFn_toLp (p := 1) (𝕜 := ℝ) μ f)

/-- The Bochner integral varies continuously in the uniform topology on continuous functions. -/
theorem continuous_integral (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun f : C(X, V) => ∫ x, f x ∂μ) := by
  exact (integralCLM (V := V) μ).continuous.congr (integralCLM_apply μ)

end ContinuousMap

namespace WeightedSphereMoments

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The mass depends continuously on the weight in the uniform topology. -/
theorem continuous_mass : Continuous (mass μ) :=
  ContinuousMap.continuous_integral μ

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [SecondCountableTopologyEither X V]

/-- The vector moment depends jointly continuously on the weight and map in
their uniform topologies. -/
theorem continuous_moment :
    Continuous (fun p : C(X, ℝ) × C(X, V) => moment μ p.1 p.2) := by
  have hmul : Continuous (fun p : C(X, ℝ) × C(X, V) => p.1 • p.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.fst.eval continuous_snd).smul
      (continuous_fst.snd.eval continuous_snd)
  exact (ContinuousMap.continuous_integral μ).comp hmul

/-- The mass and moment together form a continuous coefficient map. -/
theorem continuous_coefficients :
    Continuous (fun p : C(X, ℝ) × C(X, V) => (mass μ p.1, moment μ p.1 p.2)) :=
  ((continuous_mass μ).comp continuous_fst).prodMk (continuous_moment μ)

/-- On positive weights and nonconstant unit-vector maps, the explicit unique
minimizer depends continuously on both inputs in the induced uniform topology. -/
theorem continuous_minimizer [μ.IsOpenPosMeasure] :
    Continuous (fun p : {p : C(X, ℝ) × C(X, V) //
      (∀ x, 0 < p.1 x) ∧ (∀ x, ‖p.2 x‖ = 1) ∧ ∃ x y, p.2 x ≠ p.2 y} =>
      HyperbolicMinimization.minimizer (mass μ p.val.1) (moment μ p.val.1 p.val.2)) := by
  have hc : Continuous (fun p : {p : C(X, ℝ) × C(X, V) //
      (∀ x, 0 < p.1 x) ∧ (∀ x, ‖p.2 x‖ = 1) ∧ ∃ x y, p.2 x ≠ p.2 y} =>
      (mass μ p.val.1, moment μ p.val.1 p.val.2)) :=
    (continuous_coefficients μ).comp continuous_subtype_val
  exact HyperbolicMinimization.continuous_minimizer.comp
    (hc.subtype_mk fun p => norm_moment_lt_mass μ p.val.1 p.val.2
      p.property.1 p.property.2.1 p.property.2.2)

end WeightedSphereMoments
