import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.MidpointChart
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.NearbyRays
import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse

/-! # Uniform original harmonic charts in the interior annulus of Theorem 8.6 -/
noncomputable section
open Set Metric Manifold MeasureTheory Filter
open scoped ContDiff Manifold ENNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Geometry.Curvature Tensor0SBundle
  HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- Every compact positive radial band strictly inside B₄ has a uniform chart radius for
every sufficiently late original manifold in a noncollapsed sequence satisfying the fixed
1/4-to-4 Bishop drop. The interior band may extend beyond radius two. -/
theorem exists_uniform_annular_chart_radius_of_fixed_window {v t b : ℝ}
    (hv : 0 < v) (ht : 0 < t) (hb : b < 4) :
    ∃ r > (0 : ℝ), ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
      [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
      [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
      [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
      (_hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) (δ : ℕ → ℝ),
      (∀ i, 0 ≤ δ i) → Tendsto δ atTop (𝓝 0) →
      (∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i) →
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
        (riemannianBallOf (g i) (p i) 1)) →
      Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
        logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0) →
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ =>
        Manifold.metrizableSpace (𝓡 4) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      ∀ᶠ i in atTop, ∀ x : M i, t ≤ dist x (p i) → dist x (p i) ≤ b →
        HasEllipticChart (g i) (1 / 2) 2 x r := by
  let a := (1 + max 0 b / 4) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hmax : max 0 b < 4 := max_lt (by norm_num) hb
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have hgap : b < a*4 := by dsimp [a]; linarith [le_max_right 0 b]
  let D := (1-a)*t/4
  have hD : 0 < D := by dsimp [D]; positivity [sub_pos.mpr ha₁]
  have hDt : D ≤ t/4 := by dsimp [D]; nlinarith [mul_nonneg ha.le ht.le]
  obtain ⟨w,hw,hwv⟩ := exists_lower_unit_volume_at_bounded_distance (n := 4) (by decide)
    (D := 4) (by norm_num) hv
  obtain ⟨η,hη,r,hr,H⟩ := exists_uniform_chart_of_small_triangle_excess hw hD
  let ρ := min 1 (min (a*4-b) (min D (η/2)))
  have hρ : 0 < ρ := lt_min zero_lt_one (lt_min (sub_pos.mpr hgap) (lt_min hD (half_pos hη)))
  have hρ₈ : ρ ≤ 8 := (min_le_left ..).trans (by norm_num)
  have hρb : ρ ≤ a*4-b := (min_le_right ..).trans (min_le_left ..)
  have hρD : ρ ≤ D := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hρη : ρ ≤ η/2 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨r,hr,?_⟩
  intro M _ _ _ _ _ _ _ g hg p δ hδ hδ₀ hRic
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  intro hvp hpin
  have hlower i : RicciBoundedBelow (g i) (-3 * δ i) := by
    simpa [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le (g i) (3 * δ i) (hRic i)
  have hseg := eventually_exists_nearby_radial_segment_of_fixed_window M g hg p hδ hδ₀ hlower
    hpin ha ha₁.le hρ hρ₈
  filter_upwards [hseg, hδ₀.eventually_lt_const zero_lt_one] with i hi hdi x htx hxb
  obtain ⟨y,_,z,hzx,hz,hy⟩ := hi x (by linarith)
  have h3 (z : M i) : Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 :=
    (hRic i z).trans (by linarith)
  have hx := hwv (g i) (hg i) (p i) x (by linarith)
    (by simpa using ricciBoundedBelow_of_metricRicci_norm_le (g i) 3 h3) (hvp i)
  let μ := riemannianVolumeMeasure (𝓡 4) (M i) (g i)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g i)
  have hfinite : μ (riemannianBallOf (g i) x 1) ≠ ⊤ := by
    rw [riemannianBallOf_eq_toPseudoMetricSpace_ball]
    exact measure_ball_ne_top
  have hvx : w ≤ μ.real (riemannianBallOf (g i) x 1) := by
    simpa only [Measure.real, ENNReal.toReal_ofReal hw.le] using ENNReal.toReal_mono hfinite hx
  have hclose : dist z x < ρ := mem_ball.mp hzx
  have hzx' := dist_triangle (p i) z x
  rw [dist_comm (p i) x] at hzx'
  have hlen : t/2 ≤ dist (p i) z := by linarith
  have hlong : t/2 ≤ dist (p i) y := hlen.trans (hz.le.trans
    (mul_le_of_le_one_left dist_nonneg ha₁.le))
  have hzy : 2*D ≤ dist z y := by
    rw [hy]
    have h := mul_le_mul_of_nonneg_left hlong (sub_nonneg.mpr ha₁.le)
    dsimp [D]
    linarith
  have hyx : D ≤ dist y x := by linarith [dist_triangle z x y, dist_comm y x]
  have hsum : dist (p i) z + dist z y = dist (p i) y := by rw [hz,hy]; ring
  have hex : dist (p i) x + dist y x - dist (p i) y ≤ η := by
    linarith [dist_triangle y z x, dist_comm y z,dist_comm (p i) x]
  apply H _ (g i) (hg i) x (p i) y h3 hvx _ hyx hex
  change D ≤ dist (p i) x
  rw [dist_comm]
  linarith

end DifferentialGeometry.FourManifold
