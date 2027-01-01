import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Equation
import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Compactness
import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothProduct.EventualRicci
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.AnnularCharts

/-! Joint compactness of the metric and the distance to the original volume center. -/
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

/-- The original fixed-window drop and true Ricci norms tending to zero produce, in every
uniformly elliptic chart sequence, a common subsequence, smooth Ricci-flat limit coefficients
and a Lipschitz limit of the actual distance to the original marked point. The radial
equation holds simultaneously for all smooth tests on the inner disk. -/
theorem exists_smooth_radial_chart_limit_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i y, Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ 3 * δ i)
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {r m L : ℝ} (hr : r ≤ 1) {o : ∀ i, M i} {φ : ∀ i, OpenPartialHomeomorph E (M i)}
    (H : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i))
    {a B : ℝ} (ha : 0 < a) (har : a < r)
    (hB : ∀ i, (riemannianEDistOf (g i) (p i) (o i)).toReal ≤ B) :
    ∃ (σ : ℕ → ℕ) (G : C(coordinateBall 4 r, MetricCoefficients 4)) (d : E → ℝ),
      IsHolderChartLimit H σ G ∧ IsWeaklyRicciFlat G ∧
      (∀ j k, ContDiffOn ℝ ∞ (limitEntry G j k) (ball 0 r)) ∧
      LipschitzOnWith (Real.toNNReal L) d (closedBall 0 a) ∧
      TendstoUniformlyOn (fun i z => (riemannianEDistOf (g (σ i)) (p (σ i))
        (φ (σ i) z)).toReal) d atTop (closedBall 0 a) ∧
      ∀ R : ℝ, B + L * a < R → R ≤ 4 → ∀ (u : E → ℝ), ContDiff ℝ ∞ u →
        support u ⊆ closedBall 0 a →
          8 * (∫ z in closedBall 0 a, limitVolumeDensity G z * u z) +
            (∫ z in closedBall 0 a, limitVolumeDensity G z *
              ((R ^ 2 - d z ^ 2) * limitTestLaplacian G u z)) = 0 := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  have he : Tendsto (fun i => 3 * δ i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ₀.const_mul 3
  obtain ⟨σ,G,hG,hflat⟩ := exists_weaklyRicciFlat_holder_chartLimit hr H he
    (fun i z => hRic i (φ i z))
  obtain ⟨τ,D,hτ,hD,hconv⟩ := exists_uniform_marked_chart_distance H p har hB σ
  let K := closedBall (0 : E) a
  let d (z : E) := if hz : z ∈ K then D ⟨z,hz⟩ else 0
  have hd (z : K) : d z = D z := dite_eq_left z.property
  let S := σ ∘ τ
  have hS : IsHolderChartLimit H S G := hG.subsequence hτ
  have hu : TendstoUniformlyOn (fun i z =>
      (riemannianEDistOf (g (S i)) (p (S i)) (φ (S i) z)).toReal) d atTop K := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    rw [show d ∘ (Subtype.val : K → E) = D from funext hd]
    exact hconv
  have hlow i : RicciBoundedBelow (g i) (-3 * δ i) := by
    simpa only [neg_mul] using ricciBoundedBelow_of_metricRicci_norm_le (g i) (3 * δ i) (hRic i)
  refine ⟨S,G,d,hS,hflat,hG.smooth_covariant (he.comp hG.strictMono.tendsto_atTop)
    (fun i z => hRic (σ i) (φ (σ i) z)),?_,hu,?_⟩
  · intro z hz w hw
    change edist (d (⟨z,hz⟩ : K)) (d (⟨w,hw⟩ : K)) ≤ _
    rw [hd,hd]
    exact hD (⟨z,hz⟩ : K) (⟨w,hw⟩ : K)
  · intro R hR hR₄ u hUs hUK
    let s := (B + L * a + R) / 2
    have hb₀ := ENNReal.toReal_nonneg.trans (hB 0)
    have hs₀ : 0 ≤ s := by
      dsimp [s]
      linarith [mul_nonneg (H 0).ellipticity.upper_nonneg ha.le]
    apply fixed_window_radial_equation_in_parameters g hg p hδ hδ₀ hlow hpin
      hS.toIsSobolevChartLimit
      (s := s) hs₀ (by dsimp [s]; linarith) hR₄ (isCompact_closedBall 0 a)
      (closedBall_subset_ball har) _ (fun z hz => hu.tendsto_at hz) hUs hUK
    rintro i _ ⟨z,hz,rfl⟩
    change riemannianEDistOf (g i) (p i) (φ i z) < ENNReal.ofReal s
    rw [← ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top (g i) (p i) (φ i z))
      ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs₀]
    have h₁ := (H i).dist_to_mark_le (p i) har hz
    dsimp only [s]
    linarith [hB i]

end DifferentialGeometry.FourManifold
