/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.RegularProductMeasure
import CheegerColdingNaber.MeasureTheory.IsometryTransport

/-! Product structure for the given normalized measured Riemannian exhaustion.
The original maps, finite limits and global measure are retained. Local finiteness,
sphere-nullity, translated-ball equality and doubling are all proved from these
inputs before Haar uniqueness is applied. Source: Cheeger--Colding I,
Proposition 1.35, pp.419--420. -/

noncomputable section
open Bundle Manifold Set Metric Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- An actual product isometry splits the original measure with a locally finite factor.
The same source maps, normalization weights and weak limits are transported;
no replacement reference measure is introduced. -/
theorem normalized_riemannian_exhaustion_exists_locallyFinite_product_factor_of_isometry
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (R : ℕ → ℝ) (hR : ∀ m, 0 < R m) (hRtop : Tendsto R atTop atTop)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace (WithLp 2 (ℝ × Z))] [BorelSpace (WithLp 2 (ℝ × Z))]
    {W : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ᵢ WithLp 2 (ℝ × Z))
    (O : W) (F : ∀ m i, riemannianClosedBallOf (g i) (o i) (R m) → W)
    (hbase : ∀ m i, F m i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = O)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (F m i x) (F m i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ m i)
    (hdense : ∀ m i z, z ∈ ball O (R m) → ∃ x, dist (F m i x) z ≤ δ m i)
    (ν : Measure W) (μ : ℕ → FiniteMeasure W)
    (hrestrict : ∀ m, (μ m : Measure W) = ν.restrict (ball O (R m))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ m i, Measurable (F m i)) →
    (∀ m, Tendsto (fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) (R m)) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          ((riemannianBallProbability (g i) (hg i) (o i) (R m) (hR m)).map
            (F m i)).toFiniteMeasure) atTop (𝓝 (μ m))) →
    ∃ η : Measure Z, IsLocallyFiniteMeasure η ∧
      ν.map (fun x => (e x).ofLp) = volume.prod η := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ
  let G := fun m i => e ∘ F m i
  let μ' : ℕ → FiniteMeasure (WithLp 2 (ℝ × Z)) := fun m => (μ m).map e
  let ν' := ν.map e
  have hbase' (m i : ℕ) : G m i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = e O := congrArg e (hbase m i)
  have hdis' (m i : ℕ) (x y : riemannianClosedBallOf (g i) (o i) (R m)) :
      |dist (G m i x) (G m i y) -
        (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ m i := by
    simpa only [G, Function.comp_apply, e.dist_eq] using hdis m i x y
  have hdense' (m i : ℕ) (z : WithLp 2 (ℝ × Z)) (hz : z ∈ ball (e O) (R m)) :
      ∃ x, dist (G m i x) z ≤ δ m i := by
    have hz' : e.symm z ∈ ball O (R m) := by
      change dist (e.symm z) O < R m
      rw [← e.dist_eq, e.apply_symm_apply]
      exact hz
    obtain ⟨x, hx⟩ := hdense m i (e.symm z) hz'
    refine ⟨x, ?_⟩
    change dist (e (F m i x)) z ≤ δ m i
    rw [← e.apply_symm_apply z, e.dist_eq]
    exact hx
  have hrestrict' (m : ℕ) : (μ' m : Measure (WithLp 2 (ℝ × Z))) =
      ν'.restrict (ball (e O) (R m)) := by
    change ((μ m : Measure W).map e) = (ν.map e).restrict (ball (e O) (R m))
    rw [hrestrict m, Measure.restrict_map e.continuous.measurable measurableSet_ball,
      e.isometry.preimage_ball]
  have hG (m i : ℕ) : Measurable (G m i) := e.continuous.measurable.comp (hF m i)
  have hweak (m : ℕ) : Tendsto (fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) (R m)) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          ((riemannianBallProbability (g i) (hg i) (o i) (R m) (hR m)).map
            (G m i)).toFiniteMeasure) atTop (𝓝 (μ' m)) := by
    have ht := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hμ m) e.continuous
    convert ht using 1
    funext i
    rw [FiniteMeasure.map_smul _ e.continuous.measurable.aemeasurable]
    congr 1
    apply FiniteMeasure.toMeasure_injective
    exact (Measure.map_map e.continuous.measurable (hF m i)).symm
  obtain ⟨η, hlocal, hη, _⟩ := normalized_riemannian_exhaustion_has_regular_product_measure
    M g hg o hn hRic R hR hRtop (e O) G hbase' δ hδ hdis' hdense' ν' μ' hrestrict' hG hweak
  refine ⟨η, hlocal, ?_⟩
  rw [Measure.map_map (WithLp.prod_continuous_ofLp 2 ℝ Z).measurable
    e.continuous.measurable] at hη
  exact hη
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
