/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.WeakMovingBalls
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weak convergence on moving balls

Bounded continuous densities reduce moving-domain weak convergence to the
corresponding mass theorem. Positive limit mass then gives convergence of the
canonical conditional probabilities. Approximating sphere masses may be nonzero.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction
namespace MeasureTheory

private theorem finite_tendsto_restrict_moving_balls
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0) :
    Tendsto (fun i => (μs i).restrict (ball (ps i) (rs i))) l (𝓝 (μ.restrict (ball p r))) ∧
    Tendsto (fun i => (μs i).restrict (closedBall (ps i) (rs i))) l
      (𝓝 (μ.restrict (closedBall p r))) := by
  have htest (f : X →ᵇ ℝ≥0) :
      Tendsto (fun i => ∫⁻ x in ball (ps i) (rs i), f x ∂(μs i : Measure X)) l
        (𝓝 (∫⁻ x in ball p r, f x ∂(μ : Measure X))) ∧
      Tendsto (fun i => ∫⁻ x in closedBall (ps i) (rs i), f x ∂(μs i : Measure X)) l
        (𝓝 (∫⁻ x in closedBall p r, f x ∂(μ : Measure X))) := by
    let ρ (ν : FiniteMeasure X) : FiniteMeasure X :=
      ⟨(ν : Measure X).withDensity (fun x => (f x : ℝ≥0∞)),
        isFiniteMeasure_withDensity (f.lintegral_lt_top_of_nnreal (ν : Measure X)).ne⟩
    have hf : Measurable (fun x => (f x : ℝ≥0∞)) :=
      ENNReal.continuous_coe.measurable.comp f.continuous.measurable
    have hρ : Tendsto (fun i => ρ (μs i)) l (𝓝 (ρ μ)) := by
      apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
      intro g
      have hg : Measurable (fun x => (g x : ℝ≥0∞)) :=
        ENNReal.continuous_coe.measurable.comp g.continuous.measurable
      simp only [ρ, FiniteMeasure.toMeasure_mk, lintegral_withDensity_eq_lintegral_mul _ hf hg]
      simpa only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, ENNReal.coe_mul] using
        (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ (f * g))
    have hs : (ρ μ : Measure X) (sphere p r) = 0 :=
      withDensity_absolutelyContinuous (μ : Measure X) _ hsphere
    have ho := ENNReal.tendsto_coe.mpr
      (FiniteMeasure.tendsto_ball_of_sphere_null hρ hp hr hs)
    have hc := ENNReal.tendsto_coe.mpr
      (FiniteMeasure.tendsto_closedBall_of_sphere_null hρ hp hr hs)
    have happly (ν : FiniteMeasure X) (A : Set X) :
        (ρ ν A : ℝ≥0∞) = ∫⁻ x in A, f x ∂(ν : Measure X) := by
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact withDensity_apply' _ _
    simp_rw [happly] at ho hc
    exact ⟨ho, hc⟩
  constructor
  · apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
    intro f
    simpa only [FiniteMeasure.restrict_measure_eq] using (htest f).1
  · apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr
    intro f
    simpa only [FiniteMeasure.restrict_measure_eq] using (htest f).2

/-- Weak convergence persists after restriction to moving balls. -/
theorem FiniteMeasure.tendsto_restrict_ball_of_sphere_null
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0) :
    Tendsto (fun i => (μs i).restrict (ball (ps i) (rs i))) l
      (𝓝 (μ.restrict (ball p r))) :=
  (finite_tendsto_restrict_moving_balls hμ hp hr hsphere).1

/-- Positive limiting mass gives convergence of the canonical conditional probabilities. -/
theorem FiniteMeasure.tendsto_normalize_restrict_ball_of_sphere_null
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0)
    (hpos : μ (ball p r) ≠ 0) :
    let : Nonempty X := ⟨p⟩
    Tendsto (fun i => ((μs i).restrict (ball (ps i) (rs i))).normalize) l
      (𝓝 ((μ.restrict (ball p r)).normalize)) := by
  let : Nonempty X := ⟨p⟩
  exact FiniteMeasure.tendsto_normalize_of_tendsto
    (FiniteMeasure.tendsto_restrict_ball_of_sphere_null hμ hp hr hsphere)
    ((μ.restrict_nonzero_iff _).mpr hpos)

/-- Weak convergence persists after restriction to moving closedBalls. -/
theorem FiniteMeasure.tendsto_restrict_closedBall_of_sphere_null
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0) :
    Tendsto (fun i => (μs i).restrict (closedBall (ps i) (rs i))) l
      (𝓝 (μ.restrict (closedBall p r))) :=
  (finite_tendsto_restrict_moving_balls hμ hp hr hsphere).2

/-- Positive limiting mass gives convergence of the canonical conditional probabilities. -/
theorem FiniteMeasure.tendsto_normalize_restrict_closedBall_of_sphere_null
    {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {ps : ι → X} {p : X}
    (hp : Tendsto ps l (𝓝 p)) {rs : ι → ℝ} {r : ℝ}
    (hr : Tendsto rs l (𝓝 r)) (hsphere : (μ : Measure X) (sphere p r) = 0)
    (hpos : μ (closedBall p r) ≠ 0) :
    let : Nonempty X := ⟨p⟩
    Tendsto (fun i => ((μs i).restrict (closedBall (ps i) (rs i))).normalize) l
      (𝓝 ((μ.restrict (closedBall p r)).normalize)) := by
  let : Nonempty X := ⟨p⟩
  exact FiniteMeasure.tendsto_normalize_of_tendsto
    (FiniteMeasure.tendsto_restrict_closedBall_of_sphere_null hμ hp hr hsphere)
    ((μ.restrict_nonzero_iff _).mpr hpos)
end MeasureTheory
