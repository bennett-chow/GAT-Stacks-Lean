/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.TangentMetric
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Curvature.RicciNorm
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.TangentNoncollapse
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Topology.Instances.ENNReal.PositiveSequence
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Measure.BallProbability

/-! Actual noncollapsed tangent realization for CN Section 2.1 and the Section 5 exclusions.
Completeness, canonical tensor scaling, Ricci decay and all-index unit-volume bounds
are proved for the same selected source centers and unchanged prescribed scales. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold _root_.Metric Filter DifferentialGeometry Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff _root_.Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (M : ℕ → Type*) [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, T2Space (M n)]
  [∀ n, T2Space (TangentBundle I (M n))]
  [∀ n, SigmaCompactSpace (M n)] [∀ n, ConnectedSpace (M n)]
/-- A tangent of an actual noncollapsed Ricci-bounded pointed limit is realized
by complete rescaled manifolds with vanishing Ricci norm and uniform unit-ball
noncollapse. The prescribed positive scales are retained, including initial terms. -/
theorem exists_noncollapsed_riemannian_tangent_realization
    (g : ∀ n, SmoothRiemannianMetric I (M n)) (hg : ∀ n, RiemannianMetricComplete (g n))
    (o : ∀ n, M n) {v : ℝ} (hv : 0 < v)
    (hRic : ∀ n z, Real.sqrt (normSq0S (g n) z 2 (metricRicciAt (g n) z)) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    (hvol : ∀ n, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I (M n) (g n) (riemannianBallOf (g n) (o n) 1))
    {Y : Type*} [mY : PseudoMetricSpace Y] (p x : Y)
    {Z : Type*} [PseudoMetricSpace Z] (q : Z)
    (h :
      let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
      let : ∀ n, RegularSpace (M n) := fun _ => inferInstance
      let : ∀ n, PseudoMetricSpace (M n) := fun n => (g n).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrzero : Tendsto r atTop (𝓝 0))
    (ht : @Metric.TendstoPointedGromovHausdorff (fun _ => Y)
      (fun n => mY.rescale (r n)⁻¹ (inv_pos.mpr (hr n))) (fun _ => x) Z _ q) :
    let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
    let : ∀ n, RegularSpace (M n) := fun _ => inferInstance
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ∀ n, M (φ n),
      let G := fun n => scaleMetric ((r n)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr n))) (g (φ n))
      (∀ n, (riemannianEDistOf (g (φ n)) (y n) (o (φ n))).toReal ≤ dist x p + 2) ∧
      (∀ n, RiemannianMetricComplete (G n)) ∧
      (let : ∀ n, PseudoMetricSpace (M (φ n)) := fun n => (G n).toPseudoMetricSpace
       Metric.TendstoPointedGromovHausdorff (fun n => M (φ n)) y q) ∧
      (∀ n z, Real.sqrt (normSq0S (G n) z 2 (metricRicciAt (G n) z)) ≤
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r n ^ 2) ∧
      Tendsto (fun n => ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r n ^ 2) atTop (𝓝 0) ∧
      ∃ κ : ℝ, 0 < κ ∧ ∀ n, ENNReal.ofReal κ ≤
        riemannianVolumeMeasure I (M (φ n)) (G n) (riemannianBallOf (G n) (y n) 1) := by
  let : ∀ n, TopologicalSpace.MetrizableSpace (M n) := fun n => Manifold.metrizableSpace I (M n)
  let : ∀ n, RegularSpace (M n) := fun _ => inferInstance
  obtain ⟨φ, hφ, y, hcenter, hlimit⟩ := exists_riemannian_tangent_realization M g o p x q h r hr ht
  let G := fun n => scaleMetric ((r n)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr n))) (g (φ n))
  have hG : ∀ n, RiemannianMetricComplete (G n) := fun n =>
    (hg (φ n)).scaleMetric _ _
  refine ⟨φ, hφ, y, hcenter, hG, hlimit, ?_, ?_, ?_⟩
  · intro n z
    dsimp [G]
    rw [metricRicci_norm_scale, inv_pow, inv_inv]
    calc
      _ ≤ r n ^ 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (hRic (φ n) z) (sq_nonneg _)
      _ = _ := mul_comm _ _
  · simpa using tendsto_const_nhds.mul (hrzero.pow 2)
  · let D := dist x p + 2
    let κ₀ := v / ((2 : ℝ) ^ Module.finrank ℝ E *
      hyperbolicRadialVolume 1 (Module.finrank ℝ E - 1) (D + 2))
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hκ : 0 < κ₀ := by
      apply div_pos hv
      exact mul_pos (pow_pos (by norm_num) _)
        (hyperbolicRadialVolume_pos (by norm_num) (by linarith))
    apply ENNReal.exists_pos_real_le_of_eventually (c := κ₀) ?_ hκ ?_
    · intro n
      exact pos_iff_ne_zero.mpr (riemannianBall_volume_ne_zero_ne_top (G n) (hG n) (y n)
        zero_lt_one).1
    · filter_upwards [hrzero.eventually_lt_const zero_lt_one] with n hn
      have hRiclower : BonnetMyers.RicciBoundedBelow (g (φ n))
          (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-((1 : ℝ) ^ 2))) := by
        simpa using ricciBoundedBelow_of_metricRicci_norm_le (g (φ n))
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) (hRic (φ n))
      exact tangent_scale_unit_ball_volume_lower (g (φ n)) (hg (φ n)) (o (φ n)) (y n)
        (by norm_num : (0 : ℝ) ≤ 1) hD hv (hr n) hn.le hRiclower (hcenter n) (hvol (φ n))
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
