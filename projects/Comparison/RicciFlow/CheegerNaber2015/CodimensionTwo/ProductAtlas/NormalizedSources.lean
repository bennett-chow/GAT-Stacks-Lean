import RicciFlow.CheegerNaber2015.AlmostSplitting.WeightedFiberLimit
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

/-! Original local Ricci bounds and weighted fiber bounds on all fixed blowup balls. -/
noncomputable section
open Manifold Set Metric Matrix WithLp Filter
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Tensor Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- On every rescaled bounded region, exact zeros have genuine elliptic harmonic charts
of coordinate radius one half, with the original choice of ellipticity. -/
theorem eventually_elliptic_charts_at_weighted_fiber_centers
    {n k : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (x : ∀ i, M i) (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k)
    (A : ℕ → Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i, IsUnit (A i))
    {m L : ℝ} {t h : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hh : Tendsto h atTop (𝓝 0))
    (hc : ∀ i, IsNormalizedFiberCenter (fun G => HarmonicRadius.ellipticHarmonicRadius G m L)
      (g i) (euclideanTuple (u i)) (s i) (x i) (t i) (h i) (ht i)) (K : ℝ) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    ∀ᶠ i in atTop, ∀ y ∈ ball (x i) K,
      euclideanTuple (normalizedFiberTuple (u i) (s i) (t i) (A i)) y = 0 →
      HarmonicRadius.HasEllipticChart (g' i) m L y (1 / 2) := by
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let R := max 1 K
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  have hsmall : Tendsto (fun i => 4 * h i * R) atTop (𝓝 0) := by
    simpa using (hh.const_mul 4).mul_const R
  filter_upwards [hsmall.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with i hi
  intro y hy hz
  have hyR : y ∈ riemannianBallOf (g' i) (x i) R := by
    change edist (x i) y < ENNReal.ofReal R
    rw [edist_comm, edist_lt_ofReal]
    exact (mem_ball.mp hy).trans_le (le_max_right ..)
  have hys := (normalizedFiberTuple_zero_iff (u i) (s i) (ht i) (hA i) y).mp
    (fun j => congrArg (fun w : Euc k => w j) hz)
  have hrad := (hc i).2.2 R hR (by linarith) y hyR hys
  exact HarmonicRadius.hasEllipticChart_of_lt_radius (by norm_num : 0 < (1 / 2 : ℝ))
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
      (by linarith : 1 / 2 < 1 - 4 * h i * R)) hrad)

/-- A uniform bound for the invariant Ricci norm on the original two-ball becomes
a vanishing bound on each fixed blowup ball about a moving center in the one-ball. -/
theorem eventually_rescaled_ricci_norm_on_moving_balls
    {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (p x : ∀ i, M i) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    {B : ℝ} (hRic : ∀ᶠ i in atTop, ∀ y ∈ riemannianBallOf (g i) (p i) 2,
      Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ B) (K : ℝ) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    ∀ᶠ i in atTop, ∀ y ∈ ball (x i) K,
      Real.sqrt (normSq0S (g' i) y 2 (metricRicciAt (g' i) y)) ≤ t i ^ 2 * B := by
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let R := max 1 K
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  filter_upwards [hRic, ht0.eventually_lt_const (show 0 < 1 / R by positivity)] with i hi hsmall
  intro y hy
  have hyR : y ∈ riemannianBallOf (g' i) (x i) R := by
    change edist (x i) y < ENNReal.ofReal R
    rw [edist_comm, edist_lt_ofReal]
    exact (mem_ball.mp hy).trans_le (le_max_right ..)
  have hball := riemannianBallOf_scaleMetric ((t i)⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i) (x i) (t i * R)
  rw [Real.sqrt_sq (inv_nonneg.mpr (ht i).le), inv_mul_cancel_left₀ (ht i).ne'] at hball
  rw [show riemannianBallOf (g' i) (x i) R = _ from hball] at hyR
  have hy2 : y ∈ riemannianBallOf (g i) (p i) 2 := by
    apply (riemannianEDistOf_triangle _ _ (x i) _).trans_lt
    apply (ENNReal.add_lt_add (hx i) hyR).trans_le
    rw [← ENNReal.ofReal_add zero_le_one (mul_nonneg (ht i).le hR.le)]
    apply ENNReal.ofReal_le_ofReal
    linarith [(lt_div_iff₀ hR).mp hsmall]
  rw [metricRicciAt_scaleMetric, sqrt_normSq0S_scaleMetric_sq _ _ (inv_pos.mpr (ht i)), inv_inv]
  exact mul_le_mul_of_nonneg_left (hi y hy2) (sq_nonneg _)

end DifferentialGeometry
