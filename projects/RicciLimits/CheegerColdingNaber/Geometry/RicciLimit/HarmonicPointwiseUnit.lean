/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.HarmonicPointwiseBoundary
import CheegerColdingNaber.Geometry.RicciLimit.LocalEnergyRecoverySequence
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicBoundaryTransplant
import CheegerColdingNaber.Geometry.Metric.RealizationUniformCollar
import CheegerColdingNaber.Geometry.RicciLimit.RealizationEnergyEnvelopeLimit

/-! Unit pointwise upper slope almost everywhere for actual harmonic limits. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- An actual one-Lipschitz harmonic limit with original unit-energy errors
has squared pointwise upper-slope energy one, and upper slope one almost everywhere
for the original intrinsic limiting probability. -/
theorem unit_pointwise_lipschitz_of_original_harmonic_limit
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
    (∫ z : S, (Metric.pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) z).toReal ^ 2
      ∂((ν : Measure Z).comap Subtype.val)) = 1 ∧
    ∀ᵐ z ∂((ν : Measure Z).comap (Subtype.val : S → Z)),
      Metric.pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) z = 1 := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hν hGi hG
  let μ := (ν : Measure Z).comap (Subtype.val : S → Z)
  let σ := fun x : S => (Metric.pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) x).toReal
  have hemb : MeasurableEmbedding (Subtype.val : S → Z) :=
    (show Isometry (Subtype.val : S → Z) from
      isometry_subtype_coe).isClosedEmbedding.measurableEmbedding
  let : IsProbabilityMeasure μ := hemb.isProbabilityMeasure_comap (by
    rw [show range (Subtype.val : S → Z) = (S : Set Z) from Subtype.range_coe]
    exact (mem_ae_iff_prob_eq_one S.isCompact.measurableSet).mpr hνS)
  have hFI : LipschitzWith 1 (F ∘ (Subtype.val : S → Z)) := by
    intro x y
    exact hFS x.property y.property
  have hm : Measurable σ := hFI.measurable_pointwiseLipschitz_toReal
  have hσ (z : S) : 0 ≤ σ z ∧ σ z ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, hFI.pointwiseLipschitz_toReal_le z⟩
  have hσsq (z : S) : σ z ^ 2 ≤ 1 := by nlinarith [hσ z]
  have hI : Integrable (fun z => σ z ^ 2) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hm.pow_const 2).aestronglyMeasurable
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (σ z))] using hσsq z
  have hlower : 1 ≤ ∫ z, σ z ^ 2 ∂μ :=
    one_le_limit_integral_pointwise_lipschitz_boundary
      M g hg o hn κ hκ hκzero hRic u hu hharm e he S O hcenter hHaus hF hF
      (r := 0) (by norm_num) (fun _ _ _ => rfl) hclose ν hνS hν hGi hG
  have hupper : (∫ z, σ z ^ 2 ∂μ) ≤ 1 := by
    have hh := integral_mono hI (integrable_const (1 : ℝ)) hσsq
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  have hE : (∫ z, σ z ^ 2 ∂μ) = 1 := le_antisymm hupper hlower
  refine ⟨hE, ?_⟩
  have hae : (fun z => σ z ^ 2) =ᵐ[μ] (fun _ => (1 : ℝ)) :=
    (integral_eq_iff_of_ae_le hI (integrable_const (1 : ℝ)) (Eventually.of_forall hσsq)).mp (by
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hE)
  filter_upwards [hae] with z hz
  have hs : σ z = 1 := by have hh := hσ z; nlinarith
  have hfinite : Metric.pointwiseLipschitz (F ∘ (Subtype.val : S → Z)) z ≠ (⊤ : ℝ≥0∞) :=
    ne_of_lt ((hFI.pointwiseLipschitz_le z).trans_lt ENNReal.coe_lt_top)
  rw [← ENNReal.ofReal_toReal hfinite]
  change ENNReal.ofReal (σ z) = 1
  rw [hs, ENNReal.ofReal_one]
end DifferentialGeometry
