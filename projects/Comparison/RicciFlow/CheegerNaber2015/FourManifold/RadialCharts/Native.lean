import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Poisson
import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothCoefficients.RicciFlat

/-! Joint production of a smooth Ricci-flat chart and the radial Poisson equation. -/
noncomputable section
open Set Filter Manifold Metric MeasureTheory Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Integral.Measure Integral.L2
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle
local notation "E" => Coordinates 4
variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]

/-- A uniform harmonic chart in the interior of the fixed volume window has a subsequential
smooth Ricci-flat metric and an actual marked distance limit satisfying Δ(d²) = 8.
The integrals use the Jacobian and inverse of precisely that metric. -/
theorem exists_ricciFlat_marked_radial_poisson_chart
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
      (∃ q, IsCoefficientMetric G har.le q ∧ (∀ z, ricciTensor q z = 0) ∧
        ∀ z w, riemannianEDistOf q z w = coefficientEDist G har.le z w) ∧
      ∀ (u : E → ℝ), ContDiff ℝ ∞ u → support u ⊆ closedBall 0 a →
        (∫ z in closedBall 0 a, limitVolumeDensity G z * (d z ^ 2 * limitTestLaplacian G u z)) =
          8 * (∫ z in closedBall 0 a, limitVolumeDensity G z * u z) := by
  obtain ⟨σ,G,d,hG,hflat,hsmooth,hL,hconv,heq⟩ :=
    exists_smooth_radial_chart_limit_of_fixed_window g hg p hδ hδ₀ hRic hpin hr H ha har hB
  have hpos (z : coordinateBall 4 r) (v : E) (hv : v ≠ 0) : 0 < G z v v := by
    have hm := (H 0).ellipticity.lower_pos
    exact (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (hG.elliptic z v).1
  refine ⟨σ,G,d,hG,hflat,hsmooth,hL,hconv,exists_ricciFlat_coefficientMetric har.le hG.symmetric
    hpos (fun j k => (hsmooth j k).mono (ball_subset_ball har.le)) hflat,?_⟩
  intro u hu huK
  let S := (B + L * a + 4) / 2
  have hs : B + L * a < S := by dsimp [S]; linarith
  have hs₄ : S < 4 := by dsimp [S]; linarith
  have hb₀ := ENNReal.toReal_nonneg.trans (hB 0)
  have hs₀ : 0 < S := (add_nonneg hb₀ (mul_nonneg (H 0).ellipticity.upper_nonneg ha.le)).trans_lt hs
  apply radial_poisson_identity_of_two_tents (isCompact_closedBall _ _)
    (closedBall_subset_ball har) hL.continuousOn (fun i j => (hG.contDiff_inverse i j).continuousOn)
    hu (R := S) (S := 4) _ (heq S hs hs₄.le u hu huK) (heq 4 hbuf le_rfl u hu huK)
  exact (sq_lt_sq' (by linarith) hs₄).ne

end DifferentialGeometry.FourManifold
