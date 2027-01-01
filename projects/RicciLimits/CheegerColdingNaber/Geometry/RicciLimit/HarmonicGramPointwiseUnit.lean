/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicGramMinimalSlope
import CheegerColdingNaber.Analysis.Sobolev.MinimalPointwiseSlope
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! Actual unit-direction pointwise energy for original harmonic Gram limits. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every fixed unit combination of the actual harmonic coordinate limits
has squared intrinsic upper-slope energy one and upper slope one almost everywhere.
The null set may depend on the fixed coefficient vector. The measure, subsequence
and all coordinate embeddings remain the original ones. -/
theorem unit_pointwise_slope_of_harmonic_gram_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    {k : ℕ} (u : ∀ i, Fin k → M i → ℝ)
    (hu : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i j) (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i j x, x ∈ riemannianBallOf (g i) (o i) 8 →
      laplacian (LeviCivita (g i)) (g i) (u i j) x = 0)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Fin k → Z → ℝ} (hF : ∀ j, LipschitzWith 1 (F j))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => Metric.hausdorffDist (range (e i)) (S : Set Z))
      atTop (𝓝 0))
    (hclose : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1,
        |u i j x - u i j (o i) - F j (e i x)| < ε)
    (ν : ProbabilityMeasure Z) (hνS : (ν : Measure Z) (S : Set Z) = 1) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 O)) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 (by norm_num)).map (e i))
      atTop (𝓝 ν) →
    (∀ i j l, IntegrableOn (fun x =>
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2) (riemannianBallOf (g i) (o i) 8)
      (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i j l, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (gradFun (g i) (u i j) x) (gradFun (g i) (u i l) x) -
        if j = l then 1 else 0) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    ∀ c : Fin k → ℝ, (∑ j, c j ^ 2) = 1 →
      LipschitzOnWith 1 (fun x => ∑ j, c j * F j x) (S : Set Z) ∧
      (∫ z : S, (Metric.pointwiseLipschitz
        ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z).toReal ^ 2
          ∂((ν : Measure Z).comap Subtype.val)) = 1 ∧
      ∀ᵐ z ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
        Metric.pointwiseLipschitz
          ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z = 1 := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG c hc
  obtain ⟨hsharp, hmin⟩ := unit_minimal_slope_of_harmonic_gram_limit
    M g hg o hn κ hκ hκzero hRic u hu hharm e he hF S hHaus hclose ν hνS O hcenter
    hν hGi hG c hc
  let μ := (ν : Measure Z).comap (Subtype.val : S → Z)
  have hemb : MeasurableEmbedding (Subtype.val : S → Z) :=
    MeasurableEmbedding.subtype_coe S.isCompact.measurableSet
  let : IsProbabilityMeasure μ := hemb.isProbabilityMeasure_comap (by
    rw [show range (Subtype.val : S → Z) = (S : Set Z) from Subtype.range_coe]
    exact (mem_ae_iff_prob_eq_one S.isCompact.measurableSet).mpr hνS)
  have hFI : LipschitzWith 1
      ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) := by
    intro x y
    exact hsharp x.property y.property
  have hmem : MemLp ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) 2 μ :=
    ContinuousMap.memLp μ ℝ (⟨_, hFI.continuous⟩ : C(S, ℝ))
  have hae := hFI.ae_pointwiseLipschitz_eq_one_of_minimal
    (hmem.toLp _) hmem.coeFn_toLp (hmin _ hmem.coeFn_toLp)
  refine ⟨hsharp, ?_, hae⟩
  calc
    (∫ z : S, (Metric.pointwiseLipschitz
      ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) z).toReal ^ 2 ∂μ) =
        ∫ _z : S, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun x hx => by
          change (Metric.pointwiseLipschitz
            ((fun x => ∑ j, c j * F j x) ∘ (Subtype.val : S → Z)) x).toReal ^ 2 = 1
          rw [hx, ENNReal.toReal_one, one_pow])
    _ = 1 := by simp
end DifferentialGeometry
