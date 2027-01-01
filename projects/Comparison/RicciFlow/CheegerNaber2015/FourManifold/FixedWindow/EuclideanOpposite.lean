import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.OrbitAngle
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.GoodQuotientScale
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.RadialGeodesic

/-! # A four-dimensional quotient observation with opposite poles is Euclidean -/
noncomputable section
open Set Metric Manifold MeasureTheory GromovHausdorff
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Geometry.Curvature Tensor0SBundle
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3 + 1) := ⟨by simp⟩

/-- A pair with small triangle excess produces separated points on the unit sphere about p. -/
theorem exists_opposite_unit_points_of_small_excess {X : Type*} [MetricSpace X]
    (p a b : X) (hgeo : ∀ x : X, ∃ γ : Path p x, ∀ s t, dist (γ s) (γ t) = dist s t * dist p x)
    (ha : 1 ≤ dist a p) (hb : 1 ≤ dist b p) (he : dist a p + dist b p - dist a b ≤ 1 / 4) :
    ∃ u v : X, dist u p = 1 ∧ dist v p = 1 ∧ 7 / 4 ≤ dist u v := by
  obtain ⟨γ,hγ⟩ := hgeo a
  obtain ⟨η,hη⟩ := hgeo b
  obtain ⟨u,hu,hu'⟩ := exists_radial_point_of_geodesic p a γ hγ 1 zero_le_one
  obtain ⟨v,hv,hv'⟩ := exists_radial_point_of_geodesic p b η hη 1 zero_le_one
  rw [min_eq_left ha] at hu
  rw [min_eq_left hb] at hv
  rw [max_eq_left (sub_nonneg.mpr ha)] at hu'
  rw [max_eq_left (sub_nonneg.mpr hb)] at hv'
  have ht := dist_triangle4 a u v b
  rw [dist_comm a u] at ht
  exact ⟨u,v,hu,hv,by linarith⟩

/-- A based radius-two observation of a free orbit space at a small-excess midpoint can
only involve the trivial group. It is therefore an actual Euclidean closed-ball observation. -/
theorem ghDistClosedBalls_euclidean_of_quotient_and_opposite
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p a b : M)
    (Q : RoundSphereQuotient.{0, 0} E 3) {ε : ℝ} (hε : ε ≤ 1 / 100)
    (H : HasRoundQuotientApproximation g hg p Q 2 ε) :
    letI := Manifold.metrizableSpace (𝓡 4) M
    letI := g.toPseudoMetricSpace
    letI := MetricSpace.ofT0PseudoMetricSpace M
    letI := hg.properSpace_toPseudoMetricSpace
    1 ≤ dist a p → 1 ≤ dist b p → dist a p + dist b p - dist a b ≤ 1 / 4 →
      ghDistClosedBalls p (0:E) 2 < ε := by
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  intro ha hb he
  obtain ⟨u,v,hu,hv,huv⟩ := exists_opposite_unit_points_of_small_excess p a b
    (exists_constant_speed_path g hg p) ha hb he
  obtain ⟨hGH,f,hf⟩ := H
  let o : closedBall p (2:ℝ) := ⟨p,mem_closedBall_self (by norm_num)⟩
  let U : closedBall p (2:ℝ) := ⟨u,mem_closedBall.mpr (by linarith)⟩
  let W : closedBall p (2:ℝ) := ⟨v,mem_closedBall.mpr (by linarith)⟩
  let O := orbitProjection Q.ρ.range 0
  have hnear (z : closedBall p (2:ℝ)) (hz : dist z.val p = 1) : dist (f z).val O ≤ 11/10 := by
    have h := (abs_le.mp (hf.distortion z o)).2
    change dist (f z).val (f o).val - dist z.val p ≤ ε at h
    have hc : dist (f o).val O ≤ ε := hf.center
    linarith [dist_triangle (f z).val (f o).val O]
  have hUD := hnear U hu
  have hWD := hnear W hv
  have hlow : 17/10 ≤ dist (f U).val (f W).val := by
    have h := (abs_le.mp (hf.distortion U W)).1
    change -ε ≤ dist (f U).val (f W).val - dist u v at h
    linarith
  have : Subsingleton Q.ρ.range := by
    rcases subsingleton_or_nontrivial Q.ρ.range with hh | hh
    · exact hh
    · have hg₁ := orbit_dist_sq_le_sum_sq_of_nontrivial Q.ρ.range (round_action_range_free Q)
        (f U).val (f W).val
      change _ ≤ dist (f U).val O ^ 2 + dist (f W).val O ^ 2 at hg₁
      exfalso
      nlinarith [pow_le_pow_left₀ dist_nonneg hUD 2, pow_le_pow_left₀ dist_nonneg hWD 2,
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17/10) hlow 2]
  simpa only [← trivialOrbitIsometry_apply, ghDistClosedBalls_map_right] using hGH

end DifferentialGeometry.FourManifold
