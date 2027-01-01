/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicBoundaryTransplant
import CheegerColdingNaber.Geometry.RicciLimit.RealizationEnergyEnvelopeLimit

/-! A measured variational lower bound from actual local Lipschitz envelopes. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every continuous ambient local Lipschitz envelope for a competitor in the
actual limit boundary class has squared integral at least one against the same
normalized limit measure. Source competitors, their lower energy comparison,
and upper energy transport are all constructed. The existence of envelopes
approaching the intrinsic target energy remains a separate obligation. -/
theorem one_le_limit_integral_lipschitz_boundary_envelope
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 O))
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    {F H₀ : Z → ℝ} {A B : ℝ≥0} (hF : LipschitzWith A F) (hH : LipschitzWith B H₀)
    {r : ℝ} (hr : r < 1)
    (hag : ∀ z ∈ (S : Set Z), r ≤ dist O z → F z = H₀ z)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - H₀ (e i x)| < ε)
    (L : Z → ℝ≥0) (hL : Continuous L)
    (hlocal : ∀ z, ∃ N : Set Z, N ∈ 𝓝 z ∧ LipschitzOnWith (L z) F N)
    (ν : ProbabilityMeasure Z) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 2,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    1 ≤ ∫ z, (L z : ℝ) ^ 2 ∂(ν : Measure Z) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG
  obtain ⟨f, hf, heq, _, _, hlower⟩ := exists_original_harmonic_boundary_transplants
    M g hg o hn κ hκ hκzero hRic u hu hharm e he S O hcenter hHaus hF hH hr hag hclose hGi hG
  have hupper := eventually_normalized_energy_le_limit_envelope
    M g hg o (fun _ => 1) (fun _ => by norm_num) e he f (fun _ => A) hf heq L hL hlocal ν hν
  let C : ℝ := ∫ z, (L z : ℝ) ^ 2 ∂(ν : Measure Z)
  by_contra hbad
  have hC : C < 1 := lt_of_not_ge hbad
  let ε := (1 - C) / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨i, hi, hj⟩ := ((hlower ε hε).and (hupper ε hε)).exists
  change 1 - ε ≤
    (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (f i) x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) at hi
  change (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (f i) x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1) ≤ C + ε at hj
  dsimp only [ε] at hi hj
  linarith
end DifferentialGeometry
