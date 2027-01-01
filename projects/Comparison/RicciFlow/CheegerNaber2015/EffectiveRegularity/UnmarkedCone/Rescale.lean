import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.BasedCone
import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse
import RicciFlow.Geometry.Metric.ClosedBallSimilarity

/-! # Based cone recognition at a fixed small radius and a moving interior point -/
noncomputable section
open Manifold Metric MeasureTheory Set
open scoped ContDiff Manifold ENNReal NNReal
namespace Metric

/-- A similarity on the source rescales the Euclidean-model comparison by exactly its factor. -/
theorem ghDistClosedBalls_euclidean_similarity {X Y E : Type*} [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {c : ℝ} (hc : 0 < c) (e : X ≃ Y) (he : ∀ x y, dist (e x) (e y) = c * dist x y)
    (p : X) (r s : ℝ≥0) (hs : (s : ℝ) = c * r) :
    ghDistClosedBalls (e p) (0 : E) s = c * ghDistClosedBalls p (0 : E) r := by
  let j : E ≃ E := ⟨(c • ·), (c⁻¹ • ·), fun x => by simp [smul_smul, hc.ne'],
    fun x => by simp [smul_smul, hc.ne']⟩
  have hd (x y : E) : dist (j x) (j y) = c * dist x y := by
    simp [j, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
  simpa only [show j (0 : E) = 0 by change c • 0 = (0 : E); simp] using
    ghDistClosedBalls_eq_of_similarities hc e j he hd p (0 : E) r s hs

end Metric
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A based chart at any fixed radius centered within two units of the noncollapsed
basepoint forces the same-radius Euclidean test. -/
theorem exists_euclidean_tolerance_of_small_based_cone {n : ℕ} (hn : 2 ≤ n) (hn₃ : n ≤ 3)
    {v ε : ℝ} (hv : 0 < v) (he : 0 < ε) :
    ∃ δ > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p x : M),
      (∀ y, Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ ((n-1 : ℕ) : ℝ)) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) →
      dist x p ≤ 2 → ∀ s : ℝ≥0, 0 < s → s ≤ 1 →
      HasBasedConeChart 0 δ s x → ghDistClosedBalls x (0 : Euc n) s < ε * s := by
  obtain ⟨w, hw, hvol'⟩ := exists_lower_unit_volume_at_bounded_distance (by omega : 0 < n)
    (by norm_num : (0:ℝ) ≤ 2) hv
  let A := Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨δ, hδ, H⟩ := exists_euclidean_closedBall_tolerance_of_low_dimensional_based_cone
    hn hn₃ (mul_pos hA hw) (show 0 < 2 * ε by linarith)
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p x hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let d : MetricSpace M := .ofT0PseudoMetricSpace M
  let hd : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hx s hs hs1 hchart
  let t := (s : ℝ) / 2
  have ht : 0 < t := half_pos hs
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith [show (s : ℝ) ≤ 1 from hs1]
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
  have hdist' (y z : M) : @dist _ d'.toDist y z = t⁻¹ * @dist _ d.toDist y z := by
    rw [hdist, inv_mul_cancel_left₀ ht.ne']
  have htest := @HasBasedConeChart.map_similarity M M d d' 0 x δ s 2 hchart t⁻¹
    (inv_pos.mpr ht) (Equiv.refl M) hdist' (by change (2 : ℝ) = t⁻¹ * s; dsimp [t]; field_simp)
  have hlow := ricciBoundedBelow_of_metricRicci_norm_le g _ hRic
  have hwV := hvol' g hg p x hx hlow hvol
  have hV := rescaled_volume_ball_lower_of_moving_center g hg x hwV
    (by simpa only [finrank_euclideanSpace_fin] using hlow)
    (show x ∈ riemannianBallOf g x 1 by
      change riemannianEDistOf g x x < ENNReal.ofReal 1
      rw [riemannianEDistOf_self]; norm_num) ht zero_lt_one (by linarith : t * 1 ≤ 2)
  have hVG : ENNReal.ofReal (A * w) ≤
      riemannianVolumeMeasure (𝓡 n) M G (riemannianBallOf G x 1) := by
    simpa only [finrank_euclideanSpace_fin, movingCenterVolumeConstant, ENNReal.ofReal_one,
      one_pow, mul_one, ENNReal.ofReal_mul hA.le, A] using hV
  have hRG (y : M) : Real.sqrt (normSq0S G y 2 (metricRicciAt G y)) ≤ ((n - 1 : ℕ) : ℝ) := by
    dsimp only [G]
    rw [metricRicci_norm_scale]
    simpa only [inv_pow, inv_inv] using (mul_le_mul_of_nonneg_left (hRic y) (sq_nonneg t)).trans
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ht.le ht₁))
  have HE := H M G hG x hRG hVG htest
  have heq := @ghDistClosedBalls_euclidean_similarity M M (Euc n) d' d
    hG.properSpace_toPseudoMetricSpace hd _ _ _ t ht (Equiv.refl M) hdist x 2 s
    (by change (s : ℝ) = t * 2; dsimp [t]; ring)
  exact heq.trans_lt ((mul_lt_mul_of_pos_left HE ht).trans_eq (by dsimp [t]; ring))

end DifferentialGeometry
