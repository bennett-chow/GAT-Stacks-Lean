import RicciFlow.CheegerNaber2015.CodimensionTwo.SharpVolumeTransfer.Riemannian
import RicciFlow.CheegerNaber2015.CodimensionTwo.MaximalVolume.Rigidity
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.Shrinking
import RicciFlow.CheegerNaber2015.AlmostSplitting.GoodFiberCoordinates

/-! Any smooth Ricci-nonnegative secondary bubble of a primary Euclidean limit is Euclidean. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- A complete smooth Ricci-nonnegative metric identified as the actual secondary pointed
limit is globally Euclidean. The original scales can shrink arbitrarily fast relative to
the errors in the original Euclidean pointed convergence. -/
theorem exists_euclidean_diffeomorph_of_secondary_blowup
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p x : ∀ i, M i) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i))
    {D : ℝ} {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Euc n) Y] [IsManifold (𝓡 n) ∞ Y]
    [T2Space Y] [T2Space (TangentBundle (𝓡 n) Y)] [SigmaCompactSpace Y] [ConnectedSpace Y]
    (G : SmoothRiemannianMetric (𝓡 n) Y) (hG : RiemannianMetricComplete G)
    (hRicY : RicciBoundedBelow G 0) (b : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (0 : Euc n) →
    (∀ᶠ i in atTop, dist (x i) (p i) ≤ D) →
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    letI := Manifold.metrizableSpace (𝓡 n) Y
    letI := G.toPseudoMetricSpace
    TendstoPointedGromovHausdorff M x b →
    (∃ J : Diffeomorph (𝓡 n) (𝓡 n) (Euc n) Y ∞,
      Diffeomorph.pullbackMetricCross G J = Geometry.standardEuclideanMetric _) ∧
      ∀ y, ellipticHarmonicRadius G (1 / 2) 2 y = ⊤ := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hprimary hD
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  have hvol (R : ℝ) (hR : 0 < R) := tendsto_blowup_ball_volume_of_euclidean_pointed_limit
    hn M g hg p x hκ hRic ht ht0 hR hprimary hD
  have hRic1 : ∀ᶠ i in atTop, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)) := by
    filter_upwards [hκ.eventually_lt_const zero_lt_one] with i hi
    simpa only [mul_one] using RicciBoundedBelow.mono_deficit hi.le (hRic i)
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hR' := eventually_blowup_global_ricci_lower M g hRic1 ht ht0
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let := Manifold.metrizableSpace (𝓡 n) Y
  let := G.toPseudoMetricSpace
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  dsimp only
  intro hsecondary
  have hmax := sharp_volume_lower_of_riemannian_pointed_limit (by omega) M g'
    (fun i => (hg i).scaleMetric _ _) x (by simpa only [finrank_euclideanSpace_fin] using hR')
    G hG hRicY b (euclideanUnitBallVolume n) hsecondary hvol
  exact exists_euclidean_diffeomorph_of_maximal_volume_growth hn G hG hRicY b
    ((eventually_gt_atTop (0 : ℝ)).mono hmax)

end DifferentialGeometry
