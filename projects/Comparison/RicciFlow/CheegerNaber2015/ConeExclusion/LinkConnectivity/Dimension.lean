import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmoothTransfer
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm
import RicciFlow.Geometry.Metric.EuclideanCone.Product
import RicciFlow.Geometry.Metric.PointedLimitIsometry

/-! Noncollapse excludes a lower-dimensional Euclidean pointed limit and the empty angular link. -/
noncomputable section
open Manifold Set Filter Metric MeasureTheory WithLp
open scoped ContDiff Manifold Topology ENNReal
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
namespace Metric
universe u

/-- Unit-ball noncollapse and a uniform upper bound of order rⁿ on source balls rule
out every Euclidean limit of strictly smaller dimension. This includes dimension zero. -/
theorem not_euclidean_pointedLimit_of_lower_dimension
    {X : ℕ → Type u} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (p : ∀ i, X i) {k n : ℕ} (hkn : k < n) (b : Euc k)
    {v C : ℝ} (hv : 0 < v) (hC : 0 < C)
    (hl : ∀ᶠ i in atTop, ENNReal.ofReal v ≤ μ i (ball (p i) 1))
    (hu : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ i in atTop, ∀ z, μ i (ball z r) ≤
      ENNReal.ofReal (C * r ^ n)) : ¬ TendstoPointedGromovHausdorff X p b := by
  intro hlim
  let ν : Measure (Euc k) := volume
  let V := ν.real (ball 0 1)
  have hV : 0 < V := by
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos ν 0 zero_lt_one).ne'
    · exact measure_ball_ne_top
  let B := ν.real (ball b 3)
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let c := (B + 1) * (C * 9 ^ n) / v
  have hc : 0 < c := by dsimp [c]; positivity
  have hsmall (y : Euc k) (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ min 1 (V / c)) :
      ENNReal.ofReal (c * r ^ n) ≤ ν (ball y r) := by
    have hpow := pow_le_pow_of_le_one hr.le (hr₁.trans (min_le_left ..)) (show k + 1 ≤ n by omega)
    have hcr := (le_div_iff₀ hc).mp (hr₁.trans (min_le_right ..))
    rw [ν.addHaar_ball_of_pos y hr, finrank_euclideanSpace_fin,
      ← ofReal_measureReal (μ := ν) (s := ball 0 1) measure_ball_ne_top,
      ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    apply ENNReal.ofReal_le_ofReal
    change c * r ^ n ≤ r ^ k * V
    rw [pow_succ] at hpow
    nlinarith [mul_le_mul_of_nonneg_left hpow hc.le,
      mul_le_mul_of_nonneg_left hcr (pow_nonneg hr.le k)]
  have H := hlim.volume_growth_lower_of_small_ball_bounds μ ν (n := n) (R := 1) (v := v)
    hC hc zero_lt_one (isCompact_closedBall ..) (by simpa using hl) hu
    ⟨min 1 (V / c), lt_min zero_lt_one (div_pos hV hc), fun z _ r hr hr₁ => hsmall z r hr hr₁⟩
  have he : v * c / (C * 9 ^ n) = B + 1 := by dsimp only [c]; field_simp
  simp only [he, one_pow, mul_one] at H
  rw [← ofReal_measureReal (μ := ν) (s := ball b 3) measure_ball_ne_top] at H
  have h := (ENNReal.ofReal_le_ofReal_iff hB).mp H
  linarith

namespace SplitCone

/-- With no angular directions, a split cone is its Euclidean axis. -/
def isometryEquiv_axes_of_isEmpty (k : ℕ) (Z : Type*) [MetricSpace Z] [IsEmpty Z] :
    SplitCone k Z ≃ᵢ Euc k := by
  have vert (x : EuclideanCone Z) : x = EuclideanCone.vertex := by
    cases x with
    | vertex => rfl
    | ray _ z => exact isEmptyElim z
  refine ⟨⟨fun x => x.fst, fun x => toLp 2 (x, EuclideanCone.vertex), ?_, fun _ => rfl⟩,
    isometry_iff_dist_eq.mpr ?_⟩
  · intro x
    apply ofLp_injective
    exact Prod.ext rfl (vert x.snd).symm
  · intro x y
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [prod_dist_sq_eq_of_L2, vert x.snd, vert y.snd, dist_self]
    simp

end SplitCone
end Metric

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure
universe u v

/-- Under the source hypotheses of (5.13), a genuinely lower-dimensional system of
horizontal axes always has a nonempty angular link. -/
theorem nonempty_link_of_ricci_norm_decay {n k : ℕ} (hn : 2 ≤ n) (hk : k < n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v₀ : ℝ} (hv : 0 < v₀) {Z : Type v} [MetricSpace Z] (b : SplitCone k Z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → TendstoPointedGromovHausdorff M p b → Nonempty Z := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  by_contra he
  let : IsEmpty Z := not_nonempty_iff.mp he
  let e := SplitCone.isometryEquiv_axes_of_isEmpty k Z
  let C := euclideanUnitBallVolume n * Real.exp (n - 1 : ℕ)
  have hC : 0 < C := mul_pos (euclideanUnitBallVolume_pos _) (Real.exp_pos _)
  have hball (i : ℕ) (z : M i) (r : ℝ) : riemannianBallOf (g i) z r = ball z r := by
    ext y
    change edist z y < ENNReal.ofReal r ↔ dist y z < r
    rw [edist_dist, dist_comm z y, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  apply not_euclidean_pointedLimit_of_lower_dimension
    (fun i => riemannianVolumeMeasure (𝓡 n) (M i) (g i)) p hk (e b) hv hC
    (by simpa only [hball] using hvol) _ (hlim.map_target_isometryEquiv e)
  intro r hr hr₁
  have hd : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  filter_upwards [hδ.eventually_lt_const hd, hRic] with i hi hnorm z
  have hRi := ricciBoundedBelow_of_metricRicci_norm_le (g i) ((n - 1 : ℕ) : ℝ)
    (fun x => (hnorm x).trans hi.le)
  simpa only [hball] using volume_ball_le_euclidean_pow_of_unit_ricci_deficit
    (by omega) (g i) (hg i) hRi z hr hr₁

end DifferentialGeometry
