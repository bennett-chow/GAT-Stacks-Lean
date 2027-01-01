import DifferentialGeometry.Geometry.Metric.Distance.Topology
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Collar
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.Separation
import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.PointedParameters
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.PointedUniqueness

/-! The limiting harmonic metric isometrically parameterizes the actual pointed limit. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
  {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}

/-- The smaller parameter disk lies in the coordinate ball. -/
def innerParameter {n : ℕ} {a s : ℝ} (has : a < s) :
    closedBall (0 : Coordinates n) a → coordinateBall n s := inclusion (closedBall_subset_ball has)

/-- The limiting Sobolev harmonic metric is the intrinsic metric on a genuine neighbourhood of
the named point in the pointed GH limit. Every distance is computed using the same limit form
on the larger parameter ball, retaining the common harmonic coordinates. -/
theorem IsSobolevChartLimit.exists_ambient_parameterization (hG : IsSobolevChartLimit h σ G)
    {s a : ℝ} (ha : 0 < a) (has : a < s) (hsr : s < r) (hmargin : L * a < s * m / 3)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M o p →
      ∃ F : closedBall (0 : Coordinates n) a → Y,
        F ⟨0, mem_closedBall_self ha.le⟩ = p ∧ _root_.Topology.IsEmbedding F ∧
        LipschitzWith (Real.toNNReal L) F ∧
        (∀ z w, edist (F z) (F w) = coefficientEDist G hsr.le (innerParameter has z)
          (innerParameter has w)) ∧ ball p (a * m) ⊆ range F := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hlim
  let K := closedBall (0 : Coordinates n) a
  let z₀ : K := ⟨0, mem_closedBall_self ha.le⟩
  let f (i : ℕ) (z : K) := φ (σ i) z.val
  let D (z w : K) := coefficientEDist G hsr.le (innerParameter has z) (innerParameter has w)
  let C := Real.toNNReal L
  have hm := (h 0).ellipticity.lower_pos
  have hL := (h 0).ellipticity.upper_nonneg
  have hin (z : K) : z.val ∈ ball (0 : Coordinates n) r :=
    closedBall_subset_ball (has.trans hsr) z.2
  have hnorm (z : K) : ‖z.val‖ ≤ a := by
    simpa only [K, mem_closedBall, dist_zero_right] using z.2
  have hLip (i : ℕ) : LipschitzWith C (f i) := by
    intro z w
    have hh := (h (σ i)).chart.edist_map_le (h (σ i)).ellipticity (hin z) (hin w)
    exact hh
  have hbase (i : ℕ) : f i z₀ = o (σ i) := (h (σ i)).chart.center
  have hB (i : ℕ) (z : K) : dist (f i z) (o (σ i)) ≤ L * a := by
    rw [← hbase]
    have hh := (hLip i).dist_le_mul z z₀
    change dist (f i z) (f i z₀) ≤ (C : ℝ) * dist z.val (0 : Coordinates n) at hh
    rw [dist_zero_right, Real.coe_toNNReal _ hL] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hnorm z) hL)
  have hcov (i : ℕ) : ball (o (σ i)) (a * m) ⊆ range (f i) := by
    intro y hy
    have he : riemannianEDistOf (g (σ i)) (φ (σ i) 0) y < ENNReal.ofReal (a * m) := by
      rw [(h (σ i)).chart.center]
      change edist (o (σ i)) y < ENNReal.ofReal _
      rwa [edist_comm, edist_lt_ofReal]
    obtain ⟨z, hz, hz'⟩ := ((h (σ i)).chart.mem_image_and_edist_symm_of_edist_lt
      (h (σ i)).ellipticity 0 ha (by simpa using has.trans hsr) he).1
    exact ⟨⟨z, ball_subset_closedBall hz⟩, hz'⟩
  have hmar (z : K) : L * ‖(innerParameter has z).val‖ < s * m / 3 :=
    (mul_le_mul_of_nonneg_left (hnorm z) hL).trans_lt hmargin
  have hD (z w : K) : Tendsto (fun i => edist (f i z) (f i w)) atTop (𝓝 (D z w)) := by
    apply (hG.tendsto_coordinateEDist (ha.trans has) hsr (innerParameter has z)
      (innerParameter has w)).congr'
    filter_upwards with i
    exact (h (σ i)).coordinateEDist_eq_ambient (ha.trans has) hsr _ _ (hmar z) (hmar w)
  obtain ⟨F, hF, hlip, heq, hcover⟩ := (hlim.comp hG.strictMono.tendsto_atTop)
    |>.exists_realizing_parameter_map z₀ f hbase hLip hB (mul_pos ha hm) hcov D hD
  have hinj : Function.Injective F := by
    intro z w hw
    have hb := edist_le_inv_mul_coefficientEDist hsr.le G hm (fun q v => (hG.elliptic q v).1)
      (innerParameter has z) (innerParameter has w)
    change edist z.val w.val ≤ ENNReal.ofReal m⁻¹ * D z w at hb
    rw [← heq, hw, edist_self, mul_zero] at hb
    exact Subtype.ext (edist_le_zero.mp hb)
  exact ⟨F, hF, (hlip.continuous.isClosedEmbedding hinj).isEmbedding, hlip, heq, hcover⟩

end DifferentialGeometry.HarmonicRadius
