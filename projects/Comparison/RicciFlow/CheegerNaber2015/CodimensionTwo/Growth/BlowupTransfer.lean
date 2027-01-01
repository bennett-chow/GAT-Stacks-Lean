import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmoothTransfer
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse
import RicciFlow.CheegerNaber2015.AlmostSplitting.GoodFiberCoordinates

/-! Growth and flat rigidity for the smooth metric of a moving-center pointed blowup. -/

noncomputable section
open Manifold Bundle Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u v

/-- Eventual unit-ball noncollapse on the original sequence gives Euclidean
growth on any actual smooth Ricci-nonnegative pointed limit of the rescalings
about moving centers in the original unit balls. -/
theorem exists_volume_growth_of_moving_center_pointed_blowup
    {n : ℕ} (hn : 0 < n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p x : ∀ i, M i)
    (hx : ∀ᶠ i in atTop, x i ∈ riemannianBallOf (g i) (p i) 1)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace (Euc n) Y] [IsManifold (𝓡 n) ∞ Y]
    [T2Space Y] [T2Space (TangentBundle (𝓡 n) Y)] [SigmaCompactSpace Y] [ConnectedSpace Y]
    (G : SmoothRiemannianMetric (𝓡 n) Y) (hG : RiemannianMetricComplete G)
    (hRicY : RicciBoundedBelow G 0) (b : Y) {v₀ : ℝ} (hv₀ : 0 < v₀) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    letI : TopologicalSpace.MetrizableSpace Y := Manifold.metrizableSpace (𝓡 n) Y
    letI : PseudoMetricSpace Y := G.toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M x b →
    ∃ c : ℝ, 0 < c ∧ ∀ R : ℝ, 0 < R → ENNReal.ofReal (c * R ^ n) ≤
      riemannianVolumeMeasure (𝓡 n) Y G (riemannianBallOf G b R) := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let : TopologicalSpace.MetrizableSpace Y := Manifold.metrizableSpace (𝓡 n) Y
  let : PseudoMetricSpace Y := G.toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  dsimp only
  intro hv hlim
  have hRic' : ∀ᶠ i in atTop, RicciBoundedBelow (g' i) (-((n - 1 : ℕ) : ℝ)) := by
    simpa only [finrank_euclideanSpace_fin, mul_neg_one] using
      eventually_blowup_global_ricci_lower M g hRic ht ht0 1 zero_lt_one
  let a := Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n
  have ha : 0 < a := by dsimp [a]; positivity
  apply exists_volume_growth_of_riemannian_pointed_limit hn M g'
    (fun i => (hg i).scaleMetric _ _) x hRic' G hG hRicY b (mul_pos ha hv₀) hlim
  intro R hR
  have hRt : Tendsto (fun i => t i * R) atTop (𝓝 0) := by simpa using ht0.mul_const R
  filter_upwards [hx, hRic, hv, hRt.eventually_lt_const (by norm_num : (0 : ℝ) < 2)]
    with i hxi hRi hvi hi
  have h := rescaled_volume_ball_lower_of_moving_center (g i) (hg i) (p i) hvi
    (by simpa only [finrank_euclideanSpace_fin] using hRi) hxi (ht i) hR hi.le
  rw [finrank_euclideanSpace_fin, movingCenterVolumeConstant, ← ENNReal.ofReal_pow hR.le,
    ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (mul_nonneg ha.le hv₀.le)] at h
  exact h

end DifferentialGeometry
