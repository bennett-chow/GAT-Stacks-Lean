import RicciFlow.CheegerNaber2015.EffectiveRegularity.InteriorHarmonic
import RicciFlow.CheegerNaber2015.Stratification.ScaledSymmetry
import RicciFlow.CheegerNaber2015.HarmonicRadius.UniformRadius

/-! Original harmonic radii at every symmetric scale about the unit observation ball. -/
noncomputable section
open Manifold Metric MeasureTheory Set
open scoped ContDiff Manifold ENNReal NNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A dimension- and noncollapse-dependent factor compares the true elliptic harmonic
radius with every codimension-three symmetric scale. The source Ricci bound stays fixed. -/
theorem exists_harmonic_radius_factor_at_symmetric_scales {n : ℕ} (hn : 4 ≤ n) {v : ℝ}
    (hv : 0 < v) : ∃ ε > 0, ∃ a : ℝ, 1 ≤ a ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      ∀ x ∈ riemannianBallOf g p 1, ∀ s : ℝ≥0, 0 < s → s ≤ 1 →
        IsQuantitativelySymmetric ((n - 4) + 1) ε s x → (s : ℝ≥0∞) / 2 <
          ENNReal.ofReal a * ellipticHarmonicRadius g (1 / 2) 2 x := by
  let A := Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨ε, hε, r, hr, hr₁, H⟩ := exists_interior_harmonic_radius_of_codimension_three_ball
    (by omega : 3 ≤ n) (by omega : n - 3 ≤ (n - 4) + 1) (mul_pos hA hv)
  let a := 2 / r
  have ha : 1 ≤ a := (le_div_iff₀ hr).mpr (by linarith)
  refine ⟨ε, hε, a, ha, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let d : MetricSpace M := .ofT0PseudoMetricSpace M
  let hproper : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  intro x hx s hs hs1 hsym
  let t := (s : ℝ) / 2
  have ht : 0 < t := half_pos hs
  have hs₁ : (s : ℝ) ≤ 1 := hs1
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  let G := scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g
  have hG : RiemannianMetricComplete G := hg.scaleMetric _ _
  let d' : MetricSpace M := by
    let := G.toPseudoMetricSpace
    exact .ofT0PseudoMetricSpace M
  have hdist (y z : M) : @dist _ d.toDist y z = t * @dist _ d'.toDist y z := by
    change (riemannianEDistOf g y z).toReal = t * (riemannianEDistOf G y z).toReal
    dsimp only [G]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr ht.le), ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  have hs' := @isQuantitativelySymmetric_of_similarity M M d' d hG.properSpace_toPseudoMetricSpace
    hproper t ht (Equiv.refl M) hdist x 2 s (by change (s : ℝ) = t * 2; dsimp [t]; ring)
    ((n - 4) + 1) ε hsym
  have hlow := ricciBoundedBelow_of_metricRicci_norm_le g _ hRic
  have hV := rescaled_volume_ball_lower_of_moving_center g hg p hvol
    (by simpa only [finrank_euclideanSpace_fin] using hlow) hx ht zero_lt_one
    (by linarith : t * 1 ≤ 2)
  have hVG : ENNReal.ofReal (A * v) ≤
      riemannianVolumeMeasure (𝓡 n) M G (riemannianBallOf G x 1) := by
    simpa only [finrank_euclideanSpace_fin, movingCenterVolumeConstant, ENNReal.ofReal_one,
      one_pow, mul_one, ENNReal.ofReal_mul hA.le, A] using hV
  have hRG (y : M) : Real.sqrt (normSq0S G y 2 (metricRicciAt G y)) ≤ ((n - 1 : ℕ) : ℝ) := by
    dsimp only [G]
    rw [metricRicci_norm_scale]
    simpa only [inv_pow, inv_inv] using (mul_le_mul_of_nonneg_left (hRic y) (sq_nonneg t)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht1))
  have hch := H M G hG x hRG hVG hs' x (@mem_closedBall_self _ d'.toPseudoMetricSpace x
    _ (by norm_num))
  have hb := (hch.scaleMetric t ht).le_radius
  have hcancel : scaleMetric (t ^ 2) (sq_pos_of_pos ht) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y u w
    simp only [G, scaleMetric_inner]
    field_simp
  rw [hcancel] at hb
  apply lt_of_lt_of_le _ (mul_le_mul' (le_rfl : ENNReal.ofReal a ≤ _) hb)
  rw [← ENNReal.ofReal_mul (zero_le_one.trans ha), show a * (t * r) = (s : ℝ) by
    dsimp [a, t]; field_simp]
  have H : ENNReal.ofReal ((s : ℝ) / 2) < ENNReal.ofReal s :=
    (ENNReal.ofReal_lt_ofReal_iff (show 0 < (s : ℝ) by exact hs)).mpr (half_lt_self hs)
  simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat] using H

end DifferentialGeometry
