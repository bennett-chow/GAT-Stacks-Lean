import RicciFlow.CheegerNaber2015.FourManifold.SingularCount.OriginalLimit
import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse

/-! # Recentered unit-ball singular counts in a bounded region -/
noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
universe u

/-- All unit balls centered in a bounded region have uniformly bounded singular count. -/
theorem exists_uniform_moving_unit_singular_bound {v D : ℝ} (hv : 0 < v) (hD : 0 ≤ D) :
    ∃ N : ℕ, ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i),
      (∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3) →
      ∀ (X : Type u) [MetricSpace X] [ProperSpace X] (o : X),
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
        (riemannianBallOf (g i) (p i) 1)) →
      TendstoPointedGromovHausdorff M p o → ∀ x ∈ closedBall o D,
        (singularLocus 4 X ∩ ball x 1).encard ≤ N := by
  obtain ⟨w, hw, hwv⟩ := exists_lower_unit_volume_at_bounded_distance (n := 4) (by decide)
    (D := D + 2) (by linarith) hv
  obtain ⟨N, H⟩ := exists_local_singular_point_bound.{u} hw
  refine ⟨N, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic X _ _ o
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun _ => .ofT0PseudoMetricSpace _
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim x hx
  obtain ⟨σ, _, q, hq, hrec⟩ := hlim.exists_recentered_subsequence x
  apply H (fun i => M (σ i)) (fun i => g (σ i)) (fun i => hg (σ i)) q (fun i => hRic (σ i))
    X x _ hrec
  intro i
  apply hwv (g (σ i)) (hg (σ i)) (p (σ i)) (q i)
    ((hq i).trans (by linarith [mem_closedBall.mp hx])) _ (hvol (σ i))
  exact ricciBoundedBelow_of_metricRicci_norm_le _ _ (by simpa using hRic (σ i))

end DifferentialGeometry.FourManifold
