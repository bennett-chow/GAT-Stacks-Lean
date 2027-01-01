import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.EuclideanCenter

/-! A fixed Euclidean two-ball comparison gives genuine charts at every interior center. -/
noncomputable section
open Manifold Metric Filter Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- With any fixed global Ricci norm bound, sufficiently accurate unmarked Euclidean
two-ball comparison supplies a uniform elliptic harmonic chart radius at every
point of the original closed ball of radius 3/2. -/
theorem exists_uniform_interior_chart_radius_of_euclidean_ball {n : ℕ} (hn : 2 ≤ n) (C : ℝ) :
    ∃ δ > 0, ∃ r > 0, r ≤ 1 ∧ ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ C) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      ghDistClosedBalls p (0 : Euc n) 2 < δ →
      ∀ q ∈ closedBall p (3 / 2 : ℝ), HasEllipticChart g (1/2) 2 q r := by
  obtain ⟨R, hR, ε, hε, hε1, H⟩ := exists_euclidean_harmonic_chart_criterion.{u} hn
  let t (i : ℕ) := 1 / ((i : ℝ) + 1)
  have ht (i : ℕ) : 0 < t i := by dsimp [t]; positivity
  have h0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : Tendsto (fun i => t i * R) atTop (𝓝 0) := by simpa using h0.mul_const R
  have hRc : Tendsto (fun i => t i ^ 2 * C) atTop (𝓝 0) := by simpa using (h0.pow 2).mul_const C
  obtain ⟨i, hi1, hir, hic⟩ := ((h0.eventually_lt_const zero_lt_one).and
    ((hsmall.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).and
      (hRc.eventually_lt_const hε))).exists
  let a := t i
  have ha : 0 < a := ht i
  let δ := min (a * ε / 4) (1/24)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1/24 := min_le_right _ _
  have hδa : δ ≤ a*ε/4 := min_le_left _ _
  refine ⟨δ, hδ, a * ε, mul_pos ha hε,
    (mul_le_mul_of_nonneg_right hi1.le hε.le).trans (by simpa using hε1), ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  intro hgh q hq
  have hA := hasOpenBallApproximation_of_euclidean_closedBall (q := q) (r := a * R)
    hδ (mul_pos ha hR) (by
      change dist q p ≤ 3/2 at hq; change a * R < 1/4 at hir; linarith) hgh
  have hB : HasOpenBallApproximation q (0 : Euc n) (R / a⁻¹) (ε / a⁻¹) := by
    rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm R, mul_comm ε]
    exact hA.mono_error (by linarith)
  let G := scaleMetric (a⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) g
  have hgr (z : M) : Real.sqrt (normSq0S G z 2 (metricRicciAt G z)) ≤ ε := by
    dsimp only [G]; rw [metricRicci_norm_scale]
    simpa using (mul_le_mul_of_nonneg_left (hRic z) (sq_nonneg a)).trans hic.le
  have hB' : letI := G.toPseudoMetricSpace
      HasOpenBallApproximation q (0 : Euc n) R ε := by
    change @HasOpenBallApproximation _ _ ((scaleMetric (a⁻¹ ^ 2) _ g).toPseudoMetricSpace) _ q 0 R ε
    rw [SmoothRiemannianMetric.toPseudoMetricSpace_tangent_scale g a ha]
    exact hB.rescale_euclidean (inv_pos.mpr ha)
  have hchart := (H M G (hg.scaleMetric _ _) q hgr hB').scaleMetric a ha
  have he : scaleMetric (a ^ 2) (sq_pos_of_pos ha) G = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    dsimp only [G]; rw [scaleMetric_inner, scaleMetric_inner]; field_simp
  exact he ▸ hchart

end DifferentialGeometry
