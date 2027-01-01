/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.DirectionalLimit
import CheegerColdingNaber.MeasureTheory.DirectionalProduct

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

/-- Every given unit-normalized exhaustion with asymptotically nonnegative Ricci curvature
and an L2-product metric target has Lebesgue product measure under the canonical equivalence. -/
theorem normalized_riemannian_exhaustion_eq_volume_prod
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
    (O : WithLp 2 (ℝ × Z)) (F : ∀ m i, riemannianClosedBallOf (g i) (o i) (R m) → WithLp 2 (ℝ × Z))
    (hbase : ∀ m i, F m i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R m)
      rw [riemannianEDistOf_self]; exact bot_le⟩ = O)
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ m, Tendsto (δ m) atTop (𝓝 0))
    (hdis : ∀ m i x y, |dist (F m i x) (F m i y) -
      (riemannianEDistOf (g i) (x : M i) (y : M i)).toReal| ≤ δ m i)
    (hdense : ∀ m i z, z ∈ ball O (R m) → ∃ x, dist (F m i x) z ≤ δ m i)
    (ν : Measure (WithLp 2 (ℝ × Z))) (μ : ℕ → FiniteMeasure (WithLp 2 (ℝ × Z)))
    (hrestrict : ∀ m, (μ m : Measure (WithLp 2 (ℝ × Z))) = ν.restrict (ball O (R m))) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ m i, Measurable (F m i)) →
    (∀ m, Tendsto (fun i =>
      (riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) (R m)) /
        riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1)).toNNReal •
          ((riemannianBallProbability (g i) (hg i) (o i) (R m) (hR m)).map
            (F m i)).toFiniteMeasure) atTop (𝓝 (μ m))) →
    ∃ η : Measure Z, ν.map (WithLp.ofLp : WithLp 2 (ℝ × Z) → ℝ × Z) = volume.prod η := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hF hμ
  let : Nonempty Z := ⟨O.snd⟩
  let : IsLocallyFiniteMeasure ν := ⟨by
    intro x
    obtain ⟨m, hm⟩ := (hRtop.eventually (eventually_gt_atTop (dist x O + 1))).exists
    refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
    have hsub : ball x 1 ⊆ ball O (R m) := by
      intro y hy
      have htri := dist_triangle y x O
      exact lt_of_le_of_lt htri (by linarith [show dist y x < 1 from hy])
    have heq : (μ m : Measure (WithLp 2 (ℝ × Z))) (ball x 1) = ν (ball x 1) := by
      rw [hrestrict m, Measure.restrict_apply' measurableSet_ball, inter_eq_left.mpr hsub]
    rw [← heq]
    exact measure_lt_top _ _⟩
  apply Measure.l2Product_eq_volume_prod_of_directional_comparison ν
    (Module.finrank ℝ E) (lt_of_lt_of_le (by decide : 0 < 2) hn)
  intro p a b c d U ha hab hbc hcd hU hUann
  exact euclidean_directional_comparison_of_normalized_riemannian_exhaustion
    M g hg o hn hRic R hR hRtop O F hbase δ hδ hdis hdense ν μ hrestrict hF hμ
    p a b c d ha hab hbc hcd U hU hUann

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
