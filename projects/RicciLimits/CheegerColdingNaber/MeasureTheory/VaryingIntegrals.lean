/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Weak measure convergence with uniformly converging test functions. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology BoundedContinuousFunction

namespace MeasureTheory
/-- Weak finite-measure convergence and uniform convergence of bounded continuous
real test functions imply convergence of their varying integrals. -/
theorem FiniteMeasure.tendsto_integral_of_tendsto_boundedContinuousFunction
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {F : ι → X →ᵇ ℝ} {f : X →ᵇ ℝ}
    (hF : Tendsto F l (𝓝 f)) :
    Tendsto (fun i => ∫ x, F i x ∂(μs i : Measure X)) l
      (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hnorm : Tendsto (fun i => ‖F i - f‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hF.sub_const f).norm
  have hmass : Tendsto (fun i => ((μs i).mass : ℝ)) l (𝓝 (μ.mass : ℝ)) :=
    (NNReal.continuous_coe.tendsto μ.mass).comp hμ.mass
  have hdiff : Tendsto (fun i => ∫ x, (F i - f) x ∂(μs i : Measure X)) l (𝓝 0) := by
    apply squeeze_zero_norm
    · intro i
      convert (F i - f).norm_integral_le_mul_norm (μs i : Measure X) using 1
    · simpa only [mul_zero, Measure.real, ← FiniteMeasure.ennreal_mass,
        ENNReal.coe_toReal] using! hmass.mul hnorm
  have hfix := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  have hsum := hdiff.add hfix
  simp only [BoundedContinuousFunction.sub_apply,
    integral_sub ((F _).integrable _) (f.integrable _), sub_add_cancel, zero_add] at hsum
  exact hsum

/-- Probability-measure specialization of the joint integral convergence theorem. -/
theorem ProbabilityMeasure.tendsto_integral_of_tendsto_boundedContinuousFunction
    {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {F : ι → X →ᵇ ℝ} {f : X →ᵇ ℝ}
    (hF : Tendsto F l (𝓝 f)) :
    Tendsto (fun i => ∫ x, F i x ∂(μs i : Measure X)) l
      (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  exact FiniteMeasure.tendsto_integral_of_tendsto_boundedContinuousFunction
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mp hμ) hF

/-- Uniform approximation through the same maps used for weak pushforward
convergence transports integrals from varying probability spaces. -/
theorem ProbabilityMeasure.tendsto_integral_of_uniform_approximation
    {ι Z : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {l : Filter ι} (μs : ∀ i, ProbabilityMeasure (X i))
    (e : ∀ i, X i → Z) (he : ∀ i, AEMeasurable (e i) (μs i : Measure (X i)))
    {ν : ProbabilityMeasure Z} (hμ : Tendsto (fun i => (μs i).map (e i)) l (𝓝 ν))
    (f : ∀ i, X i → ℝ) (hf : ∀ i, Integrable (f i) (μs i : Measure (X i)))
    (g : Z →ᵇ ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᵐ x ∂(μs i : Measure (X i)),
      |f i x - g (e i x)| < ε) :
    Tendsto (fun i => ∫ x, f i x ∂(μs i : Measure (X i))) l
      (𝓝 (∫ z, g z ∂(ν : Measure Z))) := by
  have hgi (i : ι) : Integrable (fun x => g (e i x)) (μs i : Measure (X i)) :=
    (g.integrable ((μs i).map (e i) : Measure Z)).comp_aemeasurable (he i)
  have hmap (i : ι) : (∫ z, g z ∂((μs i).map (e i) : Measure Z)) =
      ∫ x, g (e i x) ∂(μs i : Measure (X i)) :=
    integral_map (he i) g.continuous.measurable.aestronglyMeasurable
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [happrox (ε / 3) (by positivity),
    Metric.tendsto_nhds.mp ht (ε / 3) (by positivity)] with i hi hti
  rw [hmap] at hti
  have hbound : |(∫ x, f i x ∂(μs i : Measure (X i))) -
      ∫ x, g (e i x) ∂(μs i : Measure (X i))| ≤ ε / 3 := by
    rw [← integral_sub (hf i) (hgi i)]
    have hb := norm_integral_le_of_norm_le_const (μ := (μs i : Measure (X i)))
      (C := ε / 3) (hi.mono fun x hx => (show ‖f i x - g (e i x)‖ < ε / 3 from hx).le)
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using hb
  have htri := dist_triangle
    (∫ x, f i x ∂(μs i : Measure (X i)))
    (∫ x, g (e i x) ∂(μs i : Measure (X i)))
    (∫ z, g z ∂(ν : Measure Z))
  simp only [Real.dist_eq] at htri hti ⊢
  linarith
end MeasureTheory
