/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.RealizationEnergyEnvelope

/-! Measured upper transport of actual source gradient energies. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The same normalized source measures and realization maps transport a
continuous local Lipschitz energy envelope to its actual limit integral.
This produces an eventual upper energy bound without assuming any source
energy convergence or derivative convergence. -/
theorem eventually_normalized_energy_le_limit_envelope
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (R : ℕ → ℝ) (hR : ∀ i, 0 < R i)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) (R i) → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (u : ∀ i, M i → ℝ) (A : ℕ → ℝ≥0)
    (hu : ∀ i x y, edist (u i x) (u i y) ≤ (A i : ℝ≥0∞) * riemannianEDistOf (g i) x y)
    {F : Z → ℝ}
    (huF : ∀ i (x : riemannianClosedBallOf (g i) (o i) (R i)), u i x = F (e i x))
    (L : Z → ℝ≥0) (hL : Continuous L)
    (hlocal : ∀ z, ∃ N : Set Z, N ∈ 𝓝 z ∧ LipschitzOnWith (L z) F N)
    (ν : ProbabilityMeasure Z) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) (R i) (hR i)).map (e i))
      atTop (𝓝 ν) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ x in riemannianBallOf (g i) (o i) (R i), normGradSqFun (g i) (u i) x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) (R i)) ≤
      (∫ z, (L z : ℝ) ^ 2 ∂(ν : Measure Z)) + ε := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hν ε hε
  let E₀ : C(Z, ℝ) := ⟨fun z => (L z : ℝ) ^ 2, (NNReal.continuous_coe.comp hL).pow 2⟩
  have ht := (ProbabilityMeasure.continuous_integral_continuousMap E₀).tendsto ν |>.comp hν
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith :
    (∫ z, E₀ z ∂(ν : Measure Z)) < (∫ z, E₀ z ∂(ν : Measure Z)) + ε))] with i hi
  exact (normalized_energy_le_integral_realization_envelope
    (g i) (hg i) (o i) (hR i) (e i) (he i) (hu i) (huF i) L hL hlocal).trans hi.le
end DifferentialGeometry
