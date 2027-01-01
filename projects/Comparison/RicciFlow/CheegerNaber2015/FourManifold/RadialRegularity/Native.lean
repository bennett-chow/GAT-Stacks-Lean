import RicciFlow.CheegerNaber2015.FourManifold.RadialRegularity.IntrinsicEquation
import RicciFlow.CheegerNaber2015.FourManifold.RadialRegularity.Smoothness

/-! Smoothness and the pointwise radial Poisson equation for the actual marked distance limit. -/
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

/-- The actual squared distance to the original volume centers converges in the chart to
a smooth function on the open disk. Relative to the smooth Ricci-flat limiting metric,
its pointwise Laplace–Beltrami operator is identically eight. -/
theorem exists_smooth_squared_distance_chart_of_fixed_window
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
        ∀ z, laplacian (LeviCivita q) q (fun y : coordinateBall 4 a => d y ^ 2) z = 8 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let : ConnectedSpace (coordinateBall 4 a) := isConnected_iff_connectedSpace.mp
    (isConnected_ball ha)
  obtain ⟨σ,G,d,hG,hflat,hsmooth,hL,hconv,⟨q,hq,hRicq,hqd⟩,heq⟩ :=
    exists_ricciFlat_marked_radial_poisson_chart g hg p hδ hδ₀ hRic hpin hr H ha har hB hbuf
  refine ⟨σ,G,d,hG,hflat,hsmooth,hL,hconv,q,hq,hRicq,hqd,?_⟩
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : E) a).exists_bound_of_continuousOn hL.continuousOn
  let U := coordinateBall 4 a
  have hd : LipschitzWith (Real.toNNReal L) (fun z : U => d z.val) :=
    fun z w => hL (ball_subset_closedBall z.property) (ball_subset_closedBall w.property)
  have hbnd (z : U) : ‖d z.val‖ ≤ (Real.toNNReal b : ℝ) :=
    (hb z (ball_subset_closedBall z.property)).trans (Real.le_coe_toNNReal b)
  have hp := lipschitzWith_mul_of_support_bound hd hd hbnd (fun z _ => hbnd z)
  let C := Real.toNNReal b * Real.toNNReal L + Real.toNNReal b * Real.toNNReal L
  have hLip (z w : U) : edist (d z.val ^ 2) (d w.val ^ 2) ≤
      ((C * Real.toNNReal m⁻¹ : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf q z w := by
    have hh := edist_le_inv_mul_coefficientEDist har.le G (H 0).ellipticity.lower_pos
      (fun y v => (hG.elliptic y v).1) z w
    calc
      _ ≤ (C : ℝ≥0∞) * edist (z : E) (w : E) := by
        simpa only [C, pow_two, Subtype.edist_eq] using hp z w
      _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal m⁻¹ * coefficientEDist G har.le z w) :=
        mul_le_mul_right hh _
      _ = _ := by rw [hqd, ENNReal.coe_mul, mul_assoc]; rfl
  apply smooth_of_lipschitz_distributional_poisson q hLip
  intro f
  exact hq.intrinsic_radial_equation (⟨0, mem_ball_self ha⟩ : U)
    (fun x hx k => hG.contracted_connection (ball_subset_ball har.le hx) k) hL.continuousOn
    heq f.val.contMDiff f.property

end DifferentialGeometry.FourManifold
