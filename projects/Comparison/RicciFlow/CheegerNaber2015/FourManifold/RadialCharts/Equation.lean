import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.IntegralLimit
import RicciFlow.CheegerNaber2015.FourManifold.AnnularEquation.LocalDefect

/-! The limiting radial Poisson equation in genuine convergent harmonic coordinates. -/
noncomputable section
open Set Filter Manifold Metric MeasureTheory Function
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Integral.Measure Integral.L2
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
local notation "E" => Coordinates 4
variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- On any convergent harmonic coordinate disk inside the original volume window, the limit
of the squared distance to the original marked point satisfies the radial Poisson identity
against every compact smooth test. Both integrals use the actual limiting metric Jacobian. -/
theorem fixed_window_radial_equation_in_parameters
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {r m L : ℝ} {o : ∀ i, M i} {φ : ∀ i, OpenPartialHomeomorph E (M i)}
    {H : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
    {G : C(coordinateBall 4 r, MetricCoefficients 4)} (hG : IsSobolevChartLimit H σ G)
    {s R : ℝ} (hs : 0 ≤ s) (hsR : s < R) (hR₄ : R ≤ 4)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ ball 0 r)
    (himg : ∀ i, φ i '' K ⊆ riemannianBallOf (g i) (p i) s)
    {d : E → ℝ} (hlim : ∀ z ∈ K, Tendsto (fun i =>
      (riemannianEDistOf (g (σ i)) (p (σ i)) (φ (σ i) z)).toReal) atTop (𝓝 (d z)))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huK : support u ⊆ K) :
    8 * (∫ z in K, limitVolumeDensity G z * u z) +
      (∫ z in K, limitVolumeDensity G z * ((R^2 - d z ^ 2) * limitTestLaplacian G u z)) = 0 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let T i := transplant (φ i) r u
  have ht i := (H i).chart.transplant_smooth_compact hu hK hKr huK
  have hcomp i : IsCompact (φ i '' K) := hK.image_of_continuousOn
    ((φ i).continuousOn.mono (hKr.trans (H i).chart.source_subset))
  let P (i : ℕ) : compactlySupportedSmoothFunctions (𝓡 4) (M i) :=
    ⟨⟨T i, (ht i).1⟩, (hcomp i).of_isClosed_subset (isClosed_tsupport _) (ht i).2⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  have hB i x : |T i x| ≤ max C 0 := by
    by_cases hx : x ∈ φ i '' K
    · obtain ⟨z,hz,rfl⟩ := hx
      have he : T i (φ i z) = u z := (H i).chart.transplant_comp u (hKr hz)
      rw [he, ← Real.norm_eq_abs]
      exact (hC z hz).trans (le_max_left ..)
    · rw [show T i x = 0 from image_eq_zero_of_notMem_tsupport fun hh => hx ((ht i).2 hh)]
      exact abs_zero.le.trans (le_max_right ..)
  have herr := (tendsto_radial_laplacian_error_of_fixed_window M g hg p hδ hδ₀ hRic hpin
    (hs.trans_lt hsR) hR₄ hs hsR (le_max_right C 0) P
    (fun i => (ht i).2.trans (himg i)) hB).comp hG.strictMono.tendsto_atTop
  let χ i := quadraticBallCutoff (g i) (p i) R
  have hχc i : Continuous (χ i) := by
    let : TopologicalSpace.MetrizableSpace (M i) := Manifold.metrizableSpace (𝓡 4) _
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    exact continuous_const.sub ((continuous_const.min (continuous_const.dist continuous_id)).pow 2)
  have hχeq i z (hz : z ∈ K) : χ i (φ i z) = R^2 -
      (riemannianEDistOf (g i) (p i) (φ i z)).toReal ^ 2 := by
    have hlt := ENNReal.toReal_lt_of_lt_ofReal (himg i (mem_image_of_mem _ hz))
    exact congrArg (fun a : ℝ => R^2 - a^2) (min_eq_right (hlt.trans hsR).le)
  have huvol i : (∫ y, (P i).val y ∂riemannianVolumeMeasure (𝓡 4) _ (g i)) =
      ∫ z in K, parameterVolumeDensity (g i) (φ i) z * u z := by
    apply ((H i).chart.integral_eq_parameterVolumeDensity (F := T i) hK.measurableSet hKr
      (ht i).1.continuous ((subset_tsupport _).trans (ht i).2)).trans
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    exact congrArg (parameterVolumeDensity (g i) (φ i) z * ·)
      ((H i).chart.transplant_comp u (hKr hz))
  have hI := hG.tendsto_density_integral hK hKr (F := fun _ => u) (b := fun z => |u z|)
    (fun _ => hu.continuous.continuousOn) hu.continuous.abs.continuousOn (fun _ _ _ => le_rfl)
    (fun _ _ => tendsto_const_nhds)
  have hJ := hG.tendsto_weighted_test_integral hK hKr hu (D := R^2) (sq_nonneg R)
    (W := fun i z => χ (σ i) (φ (σ i) z)) (fun i => (hχc _).comp_continuousOn
      ((φ (σ i)).continuousOn.mono (hKr.trans (H _).chart.source_subset)))
    (fun i z hz => by
      have h0 : 0 ≤ χ (σ i) (φ (σ i) z) :=
        (quadraticBallCutoff_properties (g _) (hg _) (p _) (hs.trans_lt hsR)).1 _
      rw [abs_of_nonneg h0, hχeq _ z hz]
      exact sub_le_self _ (sq_nonneg _))
    (fun z hz => (tendsto_const_nhds.sub ((hlim z hz).pow 2)).congr
      fun i => (hχeq _ z hz).symm)
  have hc : Tendsto (fun i => 8 + 6 * Real.sqrt (δ (σ i)) * R) atTop (𝓝 (8 : ℝ)) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hδ₀.comp hG.strictMono.tendsto_atTop)
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, zero_mul, add_zero] using
      (((hh.const_mul 6).mul_const R).const_add 8)
  apply tendsto_nhds_unique (((hc.mul hI).add hJ).congr fun i => ?_) herr
  dsimp only [Function.comp_apply]
  rw [huvol]
  apply congrArg (fun t : ℝ => (8 + 6 * Real.sqrt (δ (σ i)) * R) *
    (∫ z in K, parameterVolumeDensity (g (σ i)) (φ (σ i)) z * u z) + t)
  exact ((H (σ i)).chart.integral_mul_laplacian_transplant hu hK hKr huK (hχc (σ i))).symm

end DifferentialGeometry.FourManifold
