import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.IntegralLimit
import RicciFlow.CheegerNaber2015.FourManifold.RadialEikonal.Original

/-! The fourth-moment equation on a genuine limiting harmonic disk. -/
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

/-- The squared distance tent satisfies its limiting fourth-moment distributional equation.
All terms use the actual limiting volume Jacobian and the marked distance of the sequence. -/
theorem fixed_window_fourth_moment_in_parameters
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3 * δ i))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {r m L : ℝ} {o : ∀ i, M i} {φ : ∀ i, OpenPartialHomeomorph E (M i)}
    {H : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
    {G : C(coordinateBall 4 r, MetricCoefficients 4)} (hG : IsSobolevChartLimit H σ G)
    {R : ℝ} (hR : 0 < R) (hR₄ : R ≤ 4)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ ball 0 r)
    (himg : ∀ i, φ i '' K ⊆ riemannianBallOf (g i) (p i) R)
    {d : E → ℝ} (hlim : ∀ z ∈ K, Tendsto (fun i =>
      (riemannianEDistOf (g (σ i)) (p (σ i)) (φ (σ i) z)).toReal) atTop (𝓝 (d z)))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (huK : support u ⊆ K) :
    (∫ z in K, limitVolumeDensity G z * (((12 : ℝ)*(R^2-d z^2)-4*R^2)*u z)) +
      (∫ z in K, limitVolumeDensity G z * ((R^2-d z^2)^2*limitTestLaplacian G u z))/2 = 0 := by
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
  have herr := (tendsto_radial_fourth_moment_of_fixed_window M g hg p hδ hδ₀ hRic hpin hR
    hR₄ P (fun i => (ht i).2.trans (himg i)) hB).comp hG.strictMono.tendsto_atTop
  let χ i := quadraticBallCutoff (g i) (p i) R
  have hχc i : Continuous (χ i) := by
    let : TopologicalSpace.MetrizableSpace (M i) := Manifold.metrizableSpace (𝓡 4) _
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    exact continuous_const.sub ((continuous_const.min (continuous_const.dist continuous_id)).pow 2)
  have hχeq i z (hz : z ∈ K) : χ i (φ i z) = R^2 -
      (riemannianEDistOf (g i) (p i) (φ i z)).toReal ^ 2 := by
    have hlt := ENNReal.toReal_lt_of_lt_ofReal (himg i (mem_image_of_mem _ hz))
    exact congrArg (fun a : ℝ => R^2 - a^2) (min_eq_right hlt.le)
  let c i := 8 + 6 * Real.sqrt (δ i) * R
  let v i x := (c i+4)*χ i x-4*R^2
  have hv i : Continuous (v i) := (continuous_const.mul (hχc i)).sub continuous_const
  have huvol i : (∫ y, v i y * (P i).val y ∂riemannianVolumeMeasure (𝓡 4) _ (g i)) =
      ∫ z in K, parameterVolumeDensity (g i) (φ i) z * (v i (φ i z) * u z) := by
    apply ((H i).chart.integral_eq_parameterVolumeDensity (F := fun y => v i y * T i y)
      hK.measurableSet hKr ((hv i).mul (ht i).1.continuous) ?_).trans
    · apply setIntegral_congr_fun hK.measurableSet
      intro z hz
      dsimp only
      rw [show T i (φ i z) = _ from (H i).chart.transplant_comp u (hKr hz)]
    · exact (support_mul_subset_right _ _).trans ((subset_tsupport _).trans (ht i).2)
  have hc : Tendsto (fun i => c (σ i) + 4) atTop (𝓝 12) := by
    have hh := (hδ₀.comp hG.strictMono.tendsto_atTop).sqrt
    convert ((((hh.const_mul 6).mul_const R).const_add 8).add_const 4) using 1
    · rfl
    · norm_num
  obtain ⟨A,hA⟩ := hc.abs.bddAbove_range
  have hχbound i z (hz : z ∈ K) : |χ i (φ i z)| ≤ R^2 := by
    have hn : 0 ≤ χ i (φ i z) := (quadraticBallCutoff_properties (g i) (hg i) (p i) hR).1 _
    rw [abs_of_nonneg hn,hχeq i z hz]
    exact sub_le_self _ (sq_nonneg _)
  have hχlim z (hz : z ∈ K) : Tendsto (fun i => χ (σ i) (φ (σ i) z)) atTop (𝓝 (R^2-d z^2)) :=
    (tendsto_const_nhds.sub ((hlim z hz).pow 2)).congr (fun i => (hχeq _ z hz).symm)
  have hφ i := (φ i).continuousOn.mono (hKr.trans (H i).chart.source_subset)
  have hI := hG.tendsto_density_integral hK hKr
    (F := fun i z => v (σ i) (φ (σ i) z) * u z)
    (b := fun z => (A*R^2 + |4*R^2|) * |u z|)
    (fun i => ((hv _).comp_continuousOn (hφ _)).mul hu.continuous.continuousOn)
    (continuousOn_const.mul hu.continuous.abs.continuousOn) (fun i z hz => ?_)
    (fun z hz => ((hc.mul (hχlim z hz)).sub_const (4*R^2)).mul tendsto_const_nhds)
  · have hJ := hG.tendsto_weighted_test_integral hK hKr hu (D := (R^2)^2) (sq_nonneg _)
      (W := fun i z => (χ (σ i) (φ (σ i) z))^2)
      (fun i => ((hχc _).comp_continuousOn (hφ _)).pow 2) (fun i z hz => ?_)
      (fun z hz => (hχlim z hz).pow 2)
    · apply tendsto_nhds_unique ((hI.add (hJ.div_const 2)).congr fun i => ?_) herr
      dsimp only [Function.comp_apply]
      change _ = (∫ y, v (σ i) y * (P (σ i)).val y ∂_) + _
      rw [huvol]
      congr 2
      exact ((H (σ i)).chart.integral_mul_laplacian_transplant hu hK hKr huK
        ((hχc (σ i)).pow 2)).symm
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hχbound _ z hz) 2
  · rw [abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    change |(c (σ i)+4)*χ (σ i) (φ (σ i) z)-4*R^2| ≤ _
    calc
      _ ≤ |(c (σ i)+4)*χ (σ i) (φ (σ i) z)| + |4*R^2| := abs_sub _ _
      _ ≤ A * R^2 + |4*R^2| := by
        rw [abs_mul]
        exact add_le_add_left (mul_le_mul (hA (mem_range_self i)) (hχbound _ z hz)
          (abs_nonneg _) ((abs_nonneg _).trans (hA (mem_range_self i)))) _

end DifferentialGeometry.FourManifold
