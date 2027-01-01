import RicciFlow.CheegerNaber2015.CodimensionTwo.HarmonicRecovery.ParameterLimit

/-! Compactness of the true distance to a second marked point in moving harmonic coordinates. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ} {r m L : ℝ} {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Coordinates n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)} {o : ∀ i, M i}
  {φ : ∀ i, OpenPartialHomeomorph (Coordinates n) (M i)}
local notation "E" => Coordinates n

/-- The chart image lies in a concentric ball about an arbitrary second mark using only
the original distance to its center and the upper length bound in the parameter disk. -/
theorem IsEllipticChart.dist_to_mark_le {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (𝓡 n) ∞ X] [T2Space X]
    [SigmaCompactSpace X] [ConnectedSpace X] {q : SmoothRiemannianMetric (𝓡 n) X}
    {c : X} {ψ : OpenPartialHomeomorph E X} (h : IsEllipticChart q m L c r ψ) (p : X)
    {a : ℝ} (har : a < r) {z : E} (hz : z ∈ closedBall 0 a) :
    (riemannianEDistOf q p (ψ z)).toReal ≤ (riemannianEDistOf q p c).toReal + L * a := by
  let : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace (𝓡 n) X
  let : PseudoMetricSpace X := q.toPseudoMetricSpace
  let C := Real.toNNReal L
  have hLip : LipschitzOnWith C ψ (ball 0 r) :=
    fun _ h₁ _ h₂ => h.chart.edist_map_le h.ellipticity h₁ h₂
  change dist p (ψ z) ≤ dist p c + L * a
  apply (dist_triangle p c (ψ z)).trans
  apply add_le_add le_rfl
  rw [← h.chart.center]
  calc
    _ ≤ (C : ℝ) * dist (0 : E) z := hLip.dist_le_mul _ (mem_ball_self h.chart.radius_pos) _
      (closedBall_subset_ball har hz)
    _ ≤ L * a := by
      simpa only [C, Real.coe_toNNReal _ h.ellipticity.upper_nonneg, dist_zero_left] using
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) h.ellipticity.upper_nonneg

/-- Every bounded second marked-point sequence admits a genuine subsequential distance
function in the chart. Uniform convergence and the Lipschitz constant hold on the closed disk. -/
theorem exists_uniform_marked_chart_distance
    (h : ∀ i, IsEllipticChart (g i) m L (o i) r (φ i)) (p : ∀ i, M i)
    {a B : ℝ} (har : a < r) (hB : ∀ i, (riemannianEDistOf (g i) (p i) (o i)).toReal ≤ B)
    (σ : ℕ → ℕ) :
    ∃ (τ : ℕ → ℕ) (d : closedBall (0 : E) a → ℝ), StrictMono τ ∧
      LipschitzWith (Real.toNNReal L) d ∧
      TendstoUniformly (fun i (z : closedBall (0 : E) a) =>
        (riemannianEDistOf (g (σ (τ i))) (p (σ (τ i))) (φ (σ (τ i)) z)).toReal) d atTop := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let A := closedBall (0 : E) a
  let f i (z : A) := dist (p (σ i)) (φ (σ i) z)
  let C := Real.toNNReal L
  have hLip i : LipschitzWith C (fun z : A => φ (σ i) z.val) := fun z w =>
    (h (σ i)).chart.edist_map_le (h (σ i)).ellipticity (closedBall_subset_ball har z.property)
      (closedBall_subset_ball har w.property)
  apply Metric.exists_tendstoUniformly_subseq_of_additive_lipschitz f 0 (A := B + L * a) _
    (δ := fun _ => 0) tendsto_const_nhds
  · intro i z w
    rw [add_zero]
    exact (dist_dist_dist_le_right _ _ _).trans ((hLip i).dist_le_mul z w)
  · intro i z
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg : 0 ≤ f i z)]
    exact ((h (σ i)).dist_to_mark_le (p (σ i)) har z.property).trans
      (add_le_add (hB _) le_rfl)

end DifferentialGeometry.HarmonicRadius
