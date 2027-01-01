import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.UnitConvergence
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.Recenter
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.BishopSandwich
import DifferentialGeometry.Geometry.Measure.BallComparison

/-! Sharp Euclidean volume persists through an arbitrarily small secondary blowup. -/
noncomputable section
open Manifold MeasureTheory Filter Metric
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

universe u
variable {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
  (p x : ∀ i, M i) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
  (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i))

private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

include hn hg hκ hRic

/-- In a sequence pointed-converging to Euclidean n-space, normalized Riemannian volumes
converge to the Euclidean constant for every choice of bounded moving centers and positive
subunit radii, including radii smaller than any available approximation error. -/
theorem tendsto_normalized_volume_of_euclidean_pointed_limit
    {D : ℝ} {r : ℕ → ℝ} (hr : ∀ᶠ i in atTop, 0 < r i ∧ r i ≤ 1) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (0 : Euc n) →
    (∀ᶠ i in atTop, dist (x i) (p i) ≤ D) →
    Tendsto (fun i => (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
      (riemannianBallOf (g i) (x i) (r i)) / (r i) ^ n) atTop
      (𝓝 (euclideanUnitBallVolume n)) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim hD
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hunit := tendsto_unit_ball_volume_of_euclidean_pointed_limit hn M g hg x hκ hRic
    (hlim.recenter_normedAddCommGroup hD)
  have hE : Tendsto (fun i => Real.exp (Real.sqrt |κ i| * (n - 1 : ℕ))) atTop (𝓝 1) := by
    have hzero : Tendsto (fun i => Real.sqrt |κ i|) atTop (𝓝 0) := by
      simpa only [abs_zero, Real.sqrt_zero] using hκ.abs.sqrt
    simpa only [Function.comp_def, zero_mul, Real.exp_zero] using
      (Real.continuous_exp.tendsto _).comp (hzero.mul_const ((n - 1 : ℕ) : ℝ))
  have hbounds := hr.mono fun i hi => by
    have hRi := RicciBoundedBelow.mono_deficit (le_abs_self _) (hRic i)
    have h := normalized_volume_bounds_of_unit_ball (g i) (hg i) (abs_nonneg (κ i))
      (by simpa only [finrank_euclideanSpace_fin, neg_mul, mul_neg] using hRi) (x i) hi.1 hi.2
    exact (show _ ∧ _ from h)
  simp only [finrank_euclideanSpace_fin] at hbounds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (hbounds.mono fun _ h => h.1)
    (hbounds.mono fun _ h => h.2)
  · simpa only [Pi.div_def, div_one] using hunit.div hE one_ne_zero
  · simpa only [mul_one] using hE.const_mul (euclideanUnitBallVolume n)

/-- The exact volumes of every fixed-radius ball after the secondary blowup converge to the
Euclidean volumes. The shrinking scale may tend to zero arbitrarily quickly. -/
theorem tendsto_blowup_ball_volume_of_euclidean_pointed_limit
    {D : ℝ} {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p (0 : Euc n) →
    (∀ᶠ i in atTop, dist (x i) (p i) ≤ D) →
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    Tendsto (fun i => (riemannianVolumeMeasure (𝓡 n) (M i) (g' i)).real
      (riemannianBallOf (g' i) (x i) R)) atTop (𝓝 (euclideanUnitBallVolume n * R ^ n)) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim hD
  have hr₀ : Tendsto (fun i => t i * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using htlim.mul_const R
  have hr := (hr₀.eventually_lt_const zero_lt_one).mono fun i hi =>
    And.intro (mul_pos (ht i) hR) hi.le
  have hvol := tendsto_normalized_volume_of_euclidean_pointed_limit hn M g hg p x hκ hRic
    hr hlim hD
  apply (hvol.mul_const (R ^ n)).congr'
  filter_upwards with i
  let c := (t i)⁻¹ ^ 2
  have hc : 0 < c := sq_pos_of_pos (inv_pos.mpr (ht i))
  have he : Real.sqrt c = (t i)⁻¹ := Real.sqrt_sq (inv_nonneg.mpr (ht i).le)
  have hrad : Real.sqrt c * (t i * R) = R := by rw [he, inv_mul_cancel_left₀ (ht i).ne']
  have heq := riemannianBallOf_scaleMetric c hc (g i) (x i) (t i * R)
  rw [hrad] at heq
  change _ = (riemannianVolumeMeasure (𝓡 n) (M i) (scaleMetric c hc (g i))
    (riemannianBallOf (scaleMetric c hc (g i)) (x i) R)).toReal
  rw [heq, volume_scale_apply, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), he, finrank_euclideanSpace_fin]
  change _ / (t i * R) ^ n * R ^ n = _
  rw [mul_pow, inv_pow]
  field_simp [(ht i).ne', hR.ne']
  rfl

end DifferentialGeometry
