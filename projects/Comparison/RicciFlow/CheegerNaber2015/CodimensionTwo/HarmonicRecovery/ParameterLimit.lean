import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicRecovery.AdditiveCompactness
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Ambient

/-! Align a prescribed sequence of finite GH comparison maps with the harmonic parameters. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Euc n) (M i)}
  {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}

/-- Along a further subsequence the supplied comparison maps in the original harmonic
parameters converge uniformly to an isometric embedding for the intrinsic limit metric. -/
theorem IsSobolevChartLimit.exists_uniform_parameter_comparison (H : IsSobolevChartLimit h σ G)
    {a s : ℝ} (ha : 0 < a) (has : a < s) (hsr : s < r) (hmargin : L * a < s * m / 3)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y)
    (f : ℕ → closedBall (0 : Euc n) a → Y) {B : ℝ} (hb : ∀ i x, dist (f i x) p ≤ B)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hf : ∀ i x z, |dist (f i x) (f i z) -
      (riemannianEDistOf (g i) (φ i x) (φ i z)).toReal| ≤ η i) :
    ∃ (τ : ℕ → ℕ) (F : closedBall (0 : Euc n) a → Y), StrictMono τ ∧
      LipschitzWith (Real.toNNReal L) F ∧ TendstoUniformly (fun i => f (σ (τ i))) F atTop ∧
      ∀ z w, edist (F z) (F w) =
        coefficientEDist G hsr.le (innerParameter has z) (innerParameter has w) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let K := closedBall (0 : Euc n) a
  let C := Real.toNNReal L
  have hin (x : K) : x.val ∈ ball 0 r := closedBall_subset_ball (has.trans hsr) x.property
  have hLip (i : ℕ) : LipschitzWith C (fun x : K => φ i x.val) := fun x z =>
    (h i).chart.edist_map_le (h i).ellipticity (hin x) (hin z)
  have hcomp (i : ℕ) (x z : K) : dist (f (σ i) x) (f (σ i) z) ≤ C * dist x z + η (σ i) := by
    have he := (abs_le.mp (hf (σ i) x z)).2
    change dist (f (σ i) x) (f (σ i) z) - dist (φ (σ i) x) (φ (σ i) z) ≤ η (σ i) at he
    linarith [(hLip (σ i)).dist_le_mul x z]
  obtain ⟨τ, F, hτ, hL, hconv⟩ := Metric.exists_tendstoUniformly_subseq_of_additive_lipschitz
    (fun i => f (σ i)) p (fun i => hb (σ i)) (hη.comp H.strictMono.tendsto_atTop) hcomp
  refine ⟨τ, F, hτ, hL, hconv, fun z w => ?_⟩
  have hm (x : K) : L * ‖(innerParameter has x).val‖ < s * m / 3 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp x.property)
      (h 0).ellipticity.upper_nonneg).trans_lt hmargin
  have hg : Tendsto (fun i => edist (φ (σ i) z) (φ (σ i) w)) atTop
      (𝓝 (coefficientEDist G hsr.le (innerParameter has z) (innerParameter has w))) := by
    apply (H.tendsto_coordinateEDist (ha.trans has) hsr (innerParameter has z)
      (innerParameter has w)).congr'
    filter_upwards with i
    exact (h (σ i)).coordinateEDist_eq_ambient (ha.trans has) hsr _ _ (hm z) (hm w)
  have hη' := hη.comp (H.strictMono.comp hτ).tendsto_atTop
  have hd : Tendsto (fun i => dist (φ (σ (τ i)) z) (φ (σ (τ i)) w)) atTop
      (𝓝 (dist (F z) (F w))) := by
    apply ((hconv.tendsto_at z).dist (hconv.tendsto_at w)).congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hη'
    rw [Real.dist_eq]; exact hf (σ (τ i)) z w
  exact tendsto_nhds_unique (by simpa only [edist_dist, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto _).comp hd) (hg.comp hτ.tendsto_atTop)

end DifferentialGeometry.HarmonicRadius
