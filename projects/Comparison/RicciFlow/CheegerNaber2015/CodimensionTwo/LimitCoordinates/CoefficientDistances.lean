import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.ComparisonLimit
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.SobolevLimit

/-! Convergence of actual intrinsic parameter distances for the chosen harmonic charts. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry

private theorem relative_form_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P Q : V →L[ℝ] V →L[ℝ] ℝ} {m C : ℝ} (hC : 1 < C)
    (hd : ‖P - Q‖ ≤ (C ^ 2 - 1) * m ^ 2) (v : V)
    (hQ : m ^ 2 * ‖v‖ ^ 2 ≤ Q v v) : P v v ≤ C ^ 2 * Q v v := by
  have hdiff : ‖(P - Q) v v‖ ≤ ‖P - Q‖ * ‖v‖ ^ 2 := by
    apply (((P - Q) v).le_opNorm v).trans
    exact (mul_le_mul_of_nonneg_right ((P - Q).le_opNorm v) (norm_nonneg v)).trans_eq (by ring)
  have hc : 0 ≤ C ^ 2 - 1 := by nlinarith
  have he : P v v - Q v v ≤ (C ^ 2 - 1) * Q v v := by
    calc
      _ ≤ |P v v - Q v v| := le_abs_self _
      _ ≤ ‖P - Q‖ * ‖v‖ ^ 2 := hdiff
      _ ≤ ((C ^ 2 - 1) * m ^ 2) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      _ ≤ (C ^ 2 - 1) * Q v v := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hQ hc
  linarith

/-- The true length distance of the limiting coefficient form on the smaller parameter ball. -/
def coefficientEDist {n : ℕ} {s r : ℝ} (G : C(coordinateBall n r, MetricCoefficients n))
    (hsr : s ≤ r) (x y : coordinateBall n s) : ℝ≥0∞ :=
  quadraticLengthEDist (𝓡 n) (fun (z : coordinateBall n s) v =>
    G ⟨z, ball_subset_ball hsr z.property⟩ v v) x y

variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
  {h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)} {σ : ℕ → ℕ}
  {G : C(coordinateBall n r, MetricCoefficients n)}

/-- On every strictly smaller parameter ball, the intrinsic distances of the smooth pullback
metrics converge to the C¹-path distance computed from the limiting coefficients. -/
theorem IsSobolevChartLimit.tendsto_coordinateEDist (hG : IsSobolevChartLimit h σ G)
    {s : ℝ} (hs : 0 < s) (hsr : s < r) (x y : coordinateBall n s) :
    Tendsto (fun i => riemannianEDistOf ((h (σ i)).chart.mono hs hsr.le).coordinateMetric x y)
      atTop (𝓝 (coefficientEDist G hsr.le x y)) := by
  let inc (z : coordinateBall n s) : coordinateBall n r := ⟨z, ball_subset_ball hsr.le z.property⟩
  let P (i : ℕ) (z : coordinateBall n s) := pullbackMetricCoefficients (g (σ i)) (φ (σ i)) z.val
  let K := (Subtype.val : coordinateBall n r → Coordinates n) ⁻¹' closedBall 0 s
  have hK : IsCompact K := Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
    (isCompact_closedBall _ _) (fun z hz => ⟨⟨z, closedBall_subset_ball hsr hz⟩, rfl⟩)
  have hm := (h 0).ellipticity.lower_pos
  have hbounds (C : ℝ) (hC : 1 < C) : ∀ᶠ i in atTop, ∀ z (v : Coordinates n),
      P i z v v ≤ C ^ 2 * G (inc z) v v ∧ G (inc z) v v ≤ C ^ 2 * P i z v v := by
    have hδ : 0 < (C ^ 2 - 1) * m ^ 2 := mul_pos (by nlinarith) (sq_pos_of_pos hm)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hG.locallyUniform K hK) _ hδ] with i hi
    intro z v
    have hz : inc z ∈ K := (show dist (z : Coordinates n) 0 < s from z.property).le
    have hd : ‖P i z - G (inc z)‖ ≤ (C ^ 2 - 1) * m ^ 2 := by
      rw [← dist_eq_norm, dist_comm]; exact (hi _ hz).le
    refine ⟨relative_form_bound hC hd v (hG.elliptic _ v).1,
      relative_form_bound (m := m) hC ?_ v ?_⟩
    · rwa [norm_sub_rev]
    · exact (h (σ i)).ellipticity.lower _ (inc z).property v
  have hh := tendsto_quadraticLengthEDist_of_relative_bounds (𝓡 n)
    (fun i (z : coordinateBall n s) v => P i z v v) (fun z v => G (inc z) v v) hbounds x y
  apply hh.congr'
  filter_upwards with i
  let H := ((h (σ i)).chart.mono hs hsr.le)
  have he : (fun (z : coordinateBall n s) (v : TangentSpace (𝓡 n) z) => P i z v v) =
      fun z v => H.coordinateMetric.inner z v v :=
    funext fun z => funext fun v => (H.coordinateMetric_inner z v v).symm
  exact (congrArg (fun Q => quadraticLengthEDist (𝓡 n) Q x y) he).trans
    (quadraticLengthEDist_inner _ H.coordinateMetric x y)

end DifferentialGeometry.HarmonicRadius
