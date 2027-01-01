import RicciFlow.CheegerNaber2015.FourManifold.RadialRegularity.Native
import RicciFlow.CheegerNaber2015.FourManifold.RadialEikonal.Classical
import RicciFlow.CheegerNaber2015.FourManifold.RadialEikonal.Intrinsic
import RicciFlow.CheegerNaber2015.FourManifold.RadialRigidity.Flatness

/-! Rigidity of the actual marked distance in every fixed-window harmonic chart. -/
noncomputable section
open Set Filter Manifold Metric MeasureTheory Function
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Integral.Measure Integral.L2
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle
local notation "E" => Coordinates 4
variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]

/-- For the printed volume window the actual marked squared distance has Hessian twice the
limiting metric in each buffered harmonic disk. In dimension four the entire curvature
tensor vanishes at every point with positive marked distance. -/
theorem exists_flat_radial_chart_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i y, Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ 3 * δ i)
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {r m L : ℝ} (hr : r ≤ 1) {o : ∀ i, M i} {φ : ∀ i, OpenPartialHomeomorph E (M i)}
    (H : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {a B : ℝ} (ha : 0 < a) (har : a < r)
    (hB : ∀ i, (riemannianEDistOf (g i) (p i) (o i)).toReal ≤ B) (hbuf : B + L * a < 4) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall 4 r, MetricCoefficients 4)) (d : E → ℝ),
      IsHolderChartLimit H σ G ∧ IsWeaklyRicciFlat G ∧
      (∀ j k, ContDiffOn ℝ ∞ (limitEntry G j k) (ball 0 r)) ∧
      LipschitzOnWith (Real.toNNReal L) d (closedBall 0 a) ∧
      TendstoUniformlyOn (fun i z => (riemannianEDistOf (g (σ i)) (p (σ i))
        (φ (σ i) z)).toReal) d atTop (closedBall 0 a) ∧
      ∃ q, IsCoefficientMetric G har.le q ∧ (∀ z, ricciTensor q z = 0) ∧
        (∀ z w, riemannianEDistOf q z w = coefficientEDist G har.le z w) ∧
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (fun z : coordinateBall 4 a => d z ^ 2) ∧
        (∀ z, laplacian (LeviCivita q) q (fun y : coordinateBall 4 a => d y ^ 2) z = 8) ∧
        (∀ z, normGradSqFun q (fun y : coordinateBall 4 a => d y ^ 2) z = 4 * d z ^ 2) ∧
        (∀ z, hessTensorAt q (fun y : coordinateBall 4 a => d y ^ 2) z =
          (2 : ℝ) • metricTensor0S q z) ∧
        ∀ z : coordinateBall 4 a, 0 < d z ^ 2 → riemannOp (LeviCivita q) z = 0 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  obtain ⟨σ,G,d,hG,hflat,hsm,hL,hconv,q,hq,hRq,hqd,hb,hΔ⟩ :=
    exists_smooth_squared_distance_chart_of_fixed_window g hg p hδ hδ₀ hRic hpin hr H
      ha har hB hbuf
  let U := coordinateBall 4 a
  let R := (4 : ℝ)
  have hlow i : RicciBoundedBelow (g i) (-3 * δ i) := by
    simpa only [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le (g i) (3 * δ i) (hRic i)
  have himg i : φ i '' closedBall 0 a ⊆ riemannianBallOf (g i) (p i) R := by
    rintro _ ⟨z,hz,rfl⟩
    change riemannianEDistOf (g i) (p i) (φ i z) < ENNReal.ofReal R
    rw [← ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top (g i) _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (show 0 ≤ R by norm_num [R])]
    exact ((H i).dist_to_mark_le (p i) har hz).trans_lt
      ((add_le_add_left (hB i) _).trans_lt hbuf)
  have HD (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (hK : support u ⊆ closedBall 0 a) :=
    fixed_window_fourth_moment_in_parameters g hg p hδ hδ₀ hlow hpin
    hG.toIsSobolevChartLimit (R := R) (by norm_num [R]) le_rfl (isCompact_closedBall _ _)
    (closedBall_subset_ball har) himg (fun z hz => hconv.tendsto_at hz) hu hK
  let F (z : E) := 12 * (R ^ 2 - d z ^ 2) - 4 * R ^ 2
  let W (z : E) := (R ^ 2 - d z ^ 2) ^ 2
  have hχ : ContinuousOn (fun z => R ^ 2 - d z ^ 2) (ball 0 a) :=
    continuousOn_const.sub ((hL.continuousOn.mono ball_subset_closedBall).pow 2)
  have he := hq.intrinsic_weighted_laplacian (⟨0, mem_ball_self ha⟩ : U)
    (fun x hx j => hG.contracted_connection (ball_subset_ball har.le hx) j)
    (F := F) (W := W) ((continuousOn_const.mul hχ).sub continuousOn_const) (hχ.pow 2) HD
  have h₄ := pointwise_of_smooth_distributional_laplacian q
    (W := fun z : U => W z) ((contMDiff_const.sub hb).pow 2)
    (F := fun z : U => F z) ((continuous_const.mul (continuous_const.sub hb.continuous)
      ).sub continuous_const) he
  have hgrad := normGradSq_eq_of_fourth_moment q hb hΔ R h₄
  have hnon : ricciBoundedBelowOn q univ 0 := by
    intro z _ v
    rw [hRq z]
    simp
  refine ⟨σ,G,d,hG,hflat,hsm,hL,hconv,q,hq,hRq,hqd,hb,hΔ,hgrad,fun z => ?_,fun z hz => ?_⟩
  · apply hessian_eq_twice_metric_of_radial_poisson q isOpen_univ hb.contMDiffOn hnon
      (fun w _ => (hΔ w).trans (by norm_num)) (fun w _ => hgrad w) (mem_univ z)
  · exact riemannOp_eq_zero_of_radial_poisson q (by simp) hRq hb hΔ hgrad hz

end DifferentialGeometry.FourManifold
