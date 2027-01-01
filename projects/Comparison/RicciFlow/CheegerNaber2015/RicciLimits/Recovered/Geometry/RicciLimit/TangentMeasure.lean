/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.RicciDecayMeasure
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.TangentMetric
import RicciFlow.Geometry.Metric.TangentCone

/-! Sharp Euclidean measured comparison on proper tangents of actual Ricci-bounded limits.
Use CN arXiv v10 Section2.1 (2.2) for the subsequential tangent convention.
No volume noncollapse, cone structure, measure uniqueness or Hausdorff identification
is built into this normalized measure conclusion. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry _root_.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Every prescribed proper tangent of an actual two-sided Ricci-bounded limit
carries a normalized measure with sharp Euclidean comparison and null spheres. -/
theorem exists_normalized_measure_on_riemannian_tangent
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    {Y : Type*} [PseudoMetricSpace Y] (p x : Y)
    (hlim :
      let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
      let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p)
    {Z : Type*} [MetricSpace Z] [ProperSpace Z] (z : Z) (ht : Metric.IsTangentCone x z) :
    let : MeasurableSpace Z := borel Z
    let : BorelSpace Z := ⟨rfl⟩
    ∃ ν : Measure Z, IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball z 1) = 1 ∧
      (∀ a : Z, ∀ s : ℝ, 0 < s → ν (sphere a s) = 0) ∧
      (∀ a : Z, ∀ r s : ℝ, 0 < r → r ≤ s →
        ν (closedBall a s) ≤
          ENNReal.ofReal ((s / r) ^ Module.finrank ℝ E) * ν (closedBall a r)) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, RegularSpace (M i) := fun _ => inferInstance
  obtain ⟨r, hr, hzero, hscale⟩ := ht
  obtain ⟨φ, _, y, _, hreal⟩ := exists_riemannian_tangent_realization M g o p x z
    hlim r hr hscale
  let G := fun i => scaleMetric ((r i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr i))) (g (φ i))
  have hG : ∀ i, RiemannianMetricComplete (G i) := fun i => (hg (φ i)).scaleMetric _ _
  have hdecay : ∀ i a, Real.sqrt (normSq0S (G i) a 2 (metricRicciAt (G i) a)) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r i ^ 2 := by
    intro i a
    dsimp [G]
    rw [metricRicci_norm_scale, inv_pow, inv_inv]
    calc
      _ ≤ r i ^ 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (hRic (φ i) a) (sq_nonneg _)
      _ = _ := mul_comm _ _
  exact exists_normalized_measure_of_ricci_norm_decay (fun i => M (φ i)) G hG y r
    (fun i => (hr i).le) hzero hdecay z hreal
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
