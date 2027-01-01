/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocallyFiniteIsometricProductMeasure
import CheegerColdingNaber.Topology.MetricSpace.EuclideanCoordinateHead
import CheegerColdingNaber.MeasureTheory.ProductTranslationTransport
import CheegerColdingNaber.MeasureTheory.EuclideanTranslationProduct
import CheegerColdingNaber.Geometry.RicciLimit.IsometricProductMeasure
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

/-- An actual full Euclidean product isometry splits the SAME original normalized
limit measure. The Euclidean coordinate invariances are derived from its original
Riemannian measured exhaustion, and the transverse measure is locally finite. -/
theorem normalized_riemannian_exhaustion_eq_euclidean_volume_prod_of_isometry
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
    (k : ℕ) {Z : Type*} [MetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × Z))]
    [BorelSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × Z))]
    {W : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    (e : W ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Z))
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
    ∃ η : Measure Z, IsFiniteMeasureOnCompacts η ∧ ν.map (fun x => (e x).ofLp) = volume.prod η := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ
  let : Nonempty Z := ⟨(e O).snd⟩
  let : IsLocallyFiniteMeasure ν := ⟨by
    intro x
    obtain ⟨m, hm⟩ := (hRtop.eventually (eventually_gt_atTop (dist x O + 1))).exists
    refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
    have hsub : ball x 1 ⊆ ball O (R m) := by
      intro y hy
      have htri := dist_triangle y x O
      exact lt_of_le_of_lt htri (by linarith [show dist y x < 1 from hy])
    have heq : (μ m : Measure W) (ball x 1) = ν (ball x 1) := by
      rw [hrestrict m, Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr hsub]
    rw [← heq]
    exact measure_lt_top _ _⟩
  let h : W ≃ₜ EuclideanSpace ℝ (Fin k) × Z := e.toHomeomorph.trans
    (WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin k)) Z)
  let ρ : Measure (EuclideanSpace ℝ (Fin k) × Z) := ν.map h
  let : IsFiniteMeasureOnCompacts ρ := Measure.IsFiniteMeasureOnCompacts.map ν h
  have haxis (j : Fin k) (t : ℝ) :
      ρ.map (fun x => (PiLp.single 2 j t + x.1, x.2)) = ρ := by
    cases k with
    | zero => exact Fin.elim0 j
    | succ k =>
      let Q := WithLp 2 (EuclideanSpace ℝ (Fin k) × Z)
      let : MeasurableSpace Q := borel Q
      let : BorelSpace Q := ⟨rfl⟩
      let : MeasurableSpace (WithLp 2 (ℝ × Q)) := borel (WithLp 2 (ℝ × Q))
      let : BorelSpace (WithLp 2 (ℝ × Q)) := ⟨rfl⟩
      let a := euclideanCoordinateProductIsometry k j Z
      let ej : W ≃ᵢ WithLp 2 (ℝ × Q) := e.trans a
      obtain ⟨η, hηlocal, hη⟩ :=
        normalized_riemannian_exhaustion_exists_locallyFinite_product_factor_of_isometry
        M g hg o hn hRic R hR hRtop ej O F hbase δ hδ hdis hdense ν μ hrestrict hF hμ
      let : IsLocallyFiniteMeasure η := hηlocal
      let c : (EuclideanSpace ℝ (Fin (k + 1)) × Z) ≃ₜ ℝ × Q :=
        ((WithLp.homeomorphProd 2 (EuclideanSpace ℝ (Fin (k + 1))) Z).symm.trans
          a.toHomeomorph).trans (WithLp.homeomorphProd 2 ℝ Q)
      have hcρ : ρ.map c = ν.map (fun x => (ej x).ofLp) := by
        change (ν.map h).map c = _
        rw [Measure.map_map c.continuous.measurable h.continuous.measurable]
        rfl
      have hinv := Measure.map_real_translation_eq_of_product
        (ρ.map c) η (hcρ.trans hη) t
      apply Measure.map_eq_of_homeomorph_conjugate ρ c
        (fun x : EuclideanSpace ℝ (Fin (k + 1)) × Z =>
          ((PiLp.single 2 j t : EuclideanSpace ℝ (Fin (k + 1))) + x.1, x.2))
        (fun x => (t + x.1, x.2)) (by fun_prop) (by fun_prop) ?_ hinv
      funext x
      exact congrArg WithLp.ofLp
        (euclideanCoordinateProductIsometry_add_single k j t (WithLp.toLp 2 x))
  obtain ⟨η, hη, hprod⟩ :=
    Measure.eq_euclidean_volume_prod_of_coordinate_translation_invariant ρ haxis
  exact ⟨η, hη, hprod⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
