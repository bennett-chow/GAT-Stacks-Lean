import RicciFlow.CheegerNaber2015.EffectiveRegularity.ExpandingModels

/-! Return from an intermediate blowup to the fixed observation balls of the comparison cones. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe v

/-- If radius-two balls of noncollapsed bounded-Ricci manifolds have increasingly
accurate based charts from cones of rank at least n−3, the original radius-two
balls have a subsequence converging to the Euclidean radius-two ball. -/
theorem exists_euclidean_closedBall_subsequence_of_codimension_three_models {n k : ℕ} (hn : 3 ≤ n)
    (hk : n - 3 ≤ k) (M : ℕ → Type) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ (n - 1 : ℕ))
    {v₀ : ℝ} (hv : 0 < v₀) (Z : ℕ → Type v) [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)]
    {c ε : ℕ → ℝ} (hc1 : ∀ i, 1 ≤ c i) (hc : Tendsto c atTop atTop) (hε : ∀ i, 0 ≤ ε i)
    (hzero : Tendsto (fun i => c i * ε i) atTop (𝓝 0)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
    letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
    letI : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    (∀ i, ∃ f : closedBall (SplitCone.vertex : SplitCone k (Z i)) 2 →
      closedBall (p i) 2, IsBasedBallApproximation (by norm_num : (0:ℝ) ≤ 2) f (ε i)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i => ghDistClosedBalls (p (φ i)) (0 : Euc n) 2)
      atTop (𝓝 0) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let d : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let hproper : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hF
  choose F hF using hF
  have hp (i : ℕ) : 0 < c i := zero_lt_one.trans_le (hc1 i)
  let t (i : ℕ) := (c i)⁻¹
  have ht (i : ℕ) : 0 < t i := inv_pos.mpr (hp i)
  let G i := scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  have hG (i : ℕ) : RiemannianMetricComplete (G i) := (hg i).scaleMetric _ _
  let d' (i : ℕ) : MetricSpace (M i) := by
    let := (G i).toPseudoMetricSpace
    exact .ofT0PseudoMetricSpace (M i)
  have hs (i : ℕ) (x y : M i) : @dist _ (d' i).toDist x y = c i * @dist _ (d i).toDist x y := by
    change (riemannianEDistOf (G i) x y).toReal = c i * (riemannianEDistOf (g i) x y).toReal
    dsimp only [G]
    rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_pos.mpr (ht i)).le, show (t i)⁻¹ = c i by simp [t]]
  let a := Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n
  have ha : 0 < a := by dsimp [a]; positivity
  have hVG : ∀ᶠ i in atTop, ENNReal.ofReal (a * v₀) ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (G i) (riemannianBallOf (G i) (p i) 1) := by
    filter_upwards [hvol] with i hi
    have hRc := ricciBoundedBelow_of_metricRicci_norm_le (g i) _ (hRic i)
    have h := rescaled_volume_ball_lower_of_moving_center (g i) (hg i) (p i) hi
      (by simpa only [finrank_euclideanSpace_fin] using hRc) (x := p i)
      (by change riemannianEDistOf _ _ _ < _; rw [riemannianEDistOf_self]; norm_num) (ht i)
      zero_lt_one (by
        have := (inv_le_one₀ (hp i)).mpr (hc1 i); dsimp [t]; linarith)
    simpa only [finrank_euclideanSpace_fin, movingCenterVolumeConstant, ENNReal.ofReal_one,
      one_pow, mul_one, ENNReal.ofReal_mul ha.le, a] using h
  let D := ((n - 1 : ℕ) : ℝ)
  have hRG (i : ℕ) (z : M i) :
      Real.sqrt (normSq0S (G i) z 2 (metricRicciAt (G i) z)) ≤ t i ^ 2 * D := by
    dsimp only [G]; rw [metricRicci_norm_scale]
    simpa using mul_le_mul_of_nonneg_left (hRic i z) (sq_nonneg (t i))
  have ht0 : Tendsto t atTop (𝓝 0) := hc.inv_tendsto_atTop
  have hδ : Tendsto (fun i => t i ^ 2 * D) atTop (𝓝 0) := by simpa using (ht0.pow 2).mul_const D
  have htop : Tendsto (fun i => c i * 2) atTop atTop := hc.atTop_mul_const (by norm_num)
  have hmaps (i : ℕ) : ∃ f : closedBall (SplitCone.vertex : SplitCone k (Z i)) (c i * 2) →
      @closedBall _ (d' i).toPseudoMetricSpace (p i) (c i * 2),
      @IsBasedBallApproximation _ _ _ (d' i) _ _ _ (mul_nonneg (hp i).le (by norm_num)) f
        (c i * ε i) := by
    let e := SplitCone.dilationEquiv k (Z i) (c i) (hp i)
    exact ⟨_, @IsBasedBallApproximation.scale _ _ _ _ _ _ (d i) (d' i) _ _ _ _ _ _ _ _ _
      (by norm_num) (hF i) e (Equiv.refl _) (hp i) (SplitCone.dist_dilate _ _) (hs i)
      (SplitCone.dilate_vertex _ _) rfl rfl⟩
  obtain ⟨φ, hφ, _, hmodel⟩ := exists_euclidean_subsequence_of_codimension_three_expanding_models
    hn hk M
    G hG p hδ (Eventually.of_forall hRG) (mul_pos ha hv) Z (fun i => mul_pos (hp i) (by norm_num))
    htop (fun i => mul_nonneg (hp i).le (hε i)) hzero hVG hmaps
  have hm := hmodel.tendsto_ghDistClosedBalls_of_radial_target
    (fun x => ⟨(ConeDilations.ofInnerProductSpace _).radialPath x,
      (ConeDilations.ofInnerProductSpace _).dist_radialPath x⟩) (R := 2) (by norm_num)
  have hε0 : Tendsto ε atTop (𝓝 0) := squeeze_zero hε
    (fun i => le_mul_of_one_le_left (hε i) (hc1 i)) hzero
  have he := hε0.comp hφ.tendsto_atTop
  have hsmall : Tendsto (fun i => ε (φ i) / 2 + ε (φ i)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (he.div_const 2).add he
  let : ∀ i, MetricSpace (M i) := d
  let : ∀ i, ProperSpace (M i) := hproper
  refine ⟨φ, hφ, squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using hsmall.add hm)⟩
  apply (ghDistClosedBalls_triangle (p (φ i)) (SplitCone.vertex : SplitCone k (Z (φ i))) _ 2).trans
  apply add_le_add_left
  rw [ghDistClosedBalls_comm]
  exact (hF (φ i)).ghDistClosedBalls_le

end DifferentialGeometry
