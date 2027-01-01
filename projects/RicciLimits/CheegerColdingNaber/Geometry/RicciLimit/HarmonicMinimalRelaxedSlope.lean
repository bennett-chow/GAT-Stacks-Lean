/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicRelaxedSlope
import CheegerColdingNaber.Analysis.Sobolev.MinimalRelaxedSlope
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicPointwiseBoundary
import CheegerColdingNaber.Geometry.RicciLimit.LocalEnergyRecoverySequence
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicBoundaryTransplant
import CheegerColdingNaber.Geometry.Metric.RealizationUniformCollar
import CheegerColdingNaber.Geometry.RicciLimit.RealizationEnergyEnvelopeLimit

/-! Relaxed energy lower bounds for actual original harmonic limits. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Constant one is the unique minimal relaxed slope of the original harmonic
coordinate limit, in the canonical L2 space for the same intrinsic probability. -/
theorem minimal_relaxed_slope_eq_one_of_original_harmonic_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 3)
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
    {F : Z → ℝ} {A : ℝ≥0} (hF : LipschitzWith A F)
    (hFS : LipschitzOnWith 1 F (S : Set Z))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - F (e i x)| < ε)
    (ν : ProbabilityMeasure Z) (hνS : (ν : Measure Z) (S : Set Z) = 1) :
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
    ∀ f : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : S → Z)),
      (f =ᵐ[(ν : Measure Z).comap (Subtype.val : S → Z)]
        (F ∘ (Subtype.val : S → Z))) →
      IsMinimalRelaxedSlope ((ν : Measure Z).comap (Subtype.val : S → Z)) f
        ((memLp_const (1 : ℝ)).toLp (fun _ : S => (1 : ℝ))) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG f hrep
  let μ := (ν : Measure Z).comap (Subtype.val : S → Z)
  have hemb : MeasurableEmbedding (Subtype.val : S → Z) :=
    MeasurableEmbedding.subtype_coe S.isCompact.measurableSet
  let : IsProbabilityMeasure μ := hemb.isProbabilityMeasure_comap (by
    rw [show range (Subtype.val : S → Z) = (S : Set Z) from Subtype.range_coe]
    exact (mem_ae_iff_prob_eq_one S.isCompact.measurableSet).mpr hνS)
  have hFI : LipschitzWith 1 (F ∘ (Subtype.val : S → Z)) := by
    intro x y
    exact hFS x.property y.property
  apply isMinimalRelaxedSlope_one_of_energy_lower_bound μ hFI f hrep
  intro v hv
  exact one_le_relaxed_energy_of_original_harmonic_limit
    M g hg o hn κ hκ hκzero hRic u hu hharm e he S O hcenter hHaus hF hFS hclose
    ν hνS hν hGi hG f v hrep hv
end DifferentialGeometry
