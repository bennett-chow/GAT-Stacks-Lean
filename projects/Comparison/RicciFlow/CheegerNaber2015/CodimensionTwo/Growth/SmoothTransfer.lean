import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.MetricTransfer
import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmallBallDensity
import RicciFlow.CheegerNaber2015.VolumeScales.GeometryBound

/-! Euclidean-order growth on a smooth Ricci-nonnegative pointed metric limit. -/

noncomputable section
open Manifold Bundle Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u v

/-- Bishop's upper volume estimate on balls of radius at most one, with
a dimension-only coefficient for Ricci lower bound −(n−1). -/
theorem volume_ball_le_euclidean_pow_of_unit_ricci_deficit
    {n : ℕ} (hn : 0 < n) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ))) (p : M) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p r) ≤
      ENNReal.ofReal ((euclideanUnitBallVolume n * Real.exp (n - 1 : ℕ)) * r ^ n) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  have hc := (riemannianBallOf_volume_model_comparison g hg (-1)
    (by simpa only [finrank_euclideanSpace_fin, mul_neg_one] using hRic)
    p hr le_rfl (by norm_num)).2
  rw [finrank_euclideanSpace_fin] at hc
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  have hm := modelVolume_neg_le_euclidean_mul_exp n (δ := 1) (D := 1) (by norm_num) le_rfl hr.le
  rw [Real.sqrt_one, one_mul, modelVolume_zero n r hn] at hm
  apply hm.trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr.le _)
  apply mul_le_mul_of_nonneg_left _ (euclideanUnitBallVolume_pos n).le
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hr1)

/-- A smooth complete Ricci-nonnegative pointed limit inherits Euclidean lower
volume growth from eventually noncollapsed balls of the original sequence,
with only a dimension-dependent loss in the coefficient. -/
theorem exists_volume_growth_of_riemannian_pointed_limit
    {n : ℕ} (hn : 0 < n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Euc n) Y] [IsManifold (𝓡 n) ∞ Y]
    [T2Space Y] [T2Space (TangentBundle (𝓡 n) Y)] [SigmaCompactSpace Y] [ConnectedSpace Y]
    (G : SmoothRiemannianMetric (𝓡 n) Y) (hG : RiemannianMetricComplete G)
    (hRicY : RicciBoundedBelow G 0) (b : Y) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : TopologicalSpace.MetrizableSpace Y := Manifold.metrizableSpace (𝓡 n) Y
    letI : PseudoMetricSpace Y := G.toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    TendstoPointedGromovHausdorff M p b →
    (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, ENNReal.ofReal (v₀ * R ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) R)) →
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ENNReal.ofReal (c * R ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) Y G (riemannianBallOf G b R) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : TopologicalSpace.MetrizableSpace Y := Manifold.metrizableSpace (𝓡 n) Y
  let : PseudoMetricSpace Y := G.toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  intro hGH hvol
  let μ := fun i => riemannianVolumeMeasure (𝓡 n) (M i) (g i)
  let ν := riemannianVolumeMeasure (𝓡 n) Y G
  let C := euclideanUnitBallVolume n * Real.exp (n - 1 : ℕ)
  let a := compactBallDensityConstant n
  have hC : 0 < C := mul_pos (euclideanUnitBallVolume_pos _) (Real.exp_pos _)
  have ha : 0 < a := compactBallDensityConstant_pos _
  have hBX (i : ℕ) (z : M i) (r : ℝ) : riemannianBallOf (g i) z r = ball z r := by
    ext y; change edist z y < ENNReal.ofReal r ↔ dist y z < r
    rw [edist_dist, dist_comm z y, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  have hBY (z : Y) (r : ℝ) : riemannianBallOf G z r = ball z r := by
    ext y; change edist z y < ENNReal.ofReal r ↔ dist y z < r
    rw [edist_dist, dist_comm z y, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  let c := (v₀ * a / (C * 9 ^ n)) / 3 ^ n
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro R hR
  let r := R / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hrad : 3 * r = R := by dsimp [r]; ring
  have hcl : riemannianClosedBallOf G b (2 * r) = closedBall b (2 * r) := by
    ext z; change edist b z ≤ ENNReal.ofReal (2 * r) ↔ dist z b ≤ 2 * r
    rw [edist_dist, dist_comm b z, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hK : IsCompact (closedBall b (2 * r)) := hcl ▸ hG.closedEBall_isCompact b (2 * r)
  have hY := exists_uniform_small_ball_volume_lower_on_compact G hG hRicY hK
  simp only [finrank_euclideanSpace_fin, hBY] at hY
  have h' := hGH.volume_growth_lower_of_small_ball_bounds μ ν hC ha hr hK
    (by simpa only [hBX] using hvol r hr) (fun s hs hs1 => ?_) hY
  · rw [hrad, ← hBY] at h'
    convert h' using 2
    dsimp [c, r]; rw [div_pow]; ring
  · filter_upwards [hRic] with i hRi z
    simpa only [hBX] using volume_ball_le_euclidean_pow_of_unit_ricci_deficit
      hn (g i) (hg i) hRi z hs hs1

end DifferentialGeometry
