import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.InteriorBalls
import RicciFlow.CheegerNaber2015.AlmostSplitting.BlowupCompactness
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.Geodesic

/-! Moving interior centers in a sequence of radius-two Euclidean GH tests. -/
noncomputable section
open Manifold Metric Filter
open scoped Manifold ContDiff Topology NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- For arbitrary centers within distance 3/2 of the original center, every
pointed limit has a centered open 1/8-ball isometric to the Euclidean one. -/
theorem exists_euclidean_ball_of_interior_moving_center_limit
    {n : ℕ} (hn : 0 < n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p q : ∀ i, M i)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (y : Y) :
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
    letI : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
    Tendsto (fun i => ghDistClosedBalls (p i) (0 : Euc n) 2) atTop (𝓝 0) →
    (∀ᶠ i in atTop, dist (q i) (p i) ≤ 3 / 2) → TendstoPointedGromovHausdorff M q y →
    ∃ e : ball y (1 / 8 : ℝ) ≃ᵢ ball (0 : Euc n) (1 / 8 : ℝ),
      (e ⟨y, mem_ball_self (by norm_num)⟩).val = 0 := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  intro H hq hlim
  let r : ℝ≥0 := ⟨1/8, by norm_num⟩
  have hr : 0 < r := by change (0 : ℝ) < 1/8; norm_num
  have hr' : (r : ℝ) = 1/8 := rfl
  have hsmall : Tendsto (fun i => ghDistClosedBalls (q i) (0 : Euc n) r) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let d := min (ε / 40) (1 / 256)
    have hd : 0 < d := lt_min (by positivity) (by norm_num)
    have hdε : d ≤ ε / 40 := min_le_left _ _
    have hd1 : d ≤ 1 / 256 := min_le_right _ _
    filter_upwards [hq, H.eventually_lt_const hd] with i hi hi'
    have hF := hasOpenBallApproximation_of_euclidean_closedBall (q := q i) (r := 1/4) hd
      (by norm_num) (by linarith) hi'
    have h := hF.ghDistClosedBalls_le (r := r) (by positivity) (by rw [hr']; linarith)
      (by rw [hr']; linarith) (fun z => exists_constant_speed_path (g i) (hg i) (q i) z)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ ghDistClosedBalls (q i) (0 : Euc n) r
      from dist_nonneg)]
    linarith
  have hy := hlim.tendsto_ghDistClosedBalls_of_radial_target
    (exists_geodesic_of_complete_riemannian_pointed_limit M g hg q y hlim y) hr
  have hz : ghDistClosedBalls y (0 : Euc n) r = 0 := by
    apply le_antisymm _ dist_nonneg
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hy.add hsmall)
    intro i
    change ghDistClosedBalls y (0 : Euc n) r ≤ ghDistClosedBalls (q i) y r + _
    rw [ghDistClosedBalls_comm (q i) y]
    exact ghDistClosedBalls_triangle y (q i) (0 : Euc n) r
  exact exists_centered_openBall_isometry_of_ghDistClosedBalls_zero hr hz

end DifferentialGeometry
