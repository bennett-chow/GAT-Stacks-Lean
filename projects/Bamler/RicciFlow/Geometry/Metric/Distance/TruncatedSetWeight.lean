/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.Rademacher
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Bounded Lipschitz weights separating sets in the actual Riemannian distance -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [PreconnectedSpace M]

omit [I.Boundaryless] in
/-- The truncated distance to the original source set gives a bounded intrinsic
Lipschitz weight. The target threshold follows from the actual distance lower
bound, and no regularity or closedness of either set is assumed. -/
theorem exists_truncated_set_distance_weight
    (g : SmoothRiemannianMetric I M) {A B : Set M} (hA : A.Nonempty)
    {d : ℝ} (hd : 0 ≤ d) (L : ℝ≥0)
    (hsep : ∀ x ∈ B, ∀ y ∈ A, d ≤ (riemannianEDistOf g x y).toReal) :
    ∃ ψ : M → ℝ,
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ (L : ℝ) * d) ∧
      (∀ x ∈ A, ψ x = 0) ∧ (∀ x ∈ B, ψ x = (L : ℝ) * d) ∧
      (∀ x y, edist (ψ x) (ψ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      (∀ α : M, LocallyLipschitzOn (extChartAt I α).target
        (ψ ∘ (extChartAt I α).symm)) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : MetricSpace M := EMetricSpace.toMetricSpace (fun x y => riemannianEDistOf_ne_top g x y)
  let ψ : M → ℝ := fun x => (L : ℝ) * min (Metric.infDist x A) d
  have hl : LipschitzWith L ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((L : ℝ) * min (Metric.infDist x A) d)
      ((L : ℝ) * min (Metric.infDist y A) d) ≤ _
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg L.coe_nonneg]
    have hh := ((Metric.lipschitz_infDist_pt A).min_const d).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hh
    exact mul_le_mul_of_nonneg_left hh L.coe_nonneg
  refine ⟨ψ, ?_, ?_, ?_, hl, ?_⟩
  · intro x
    exact ⟨mul_nonneg L.coe_nonneg (le_min (Metric.infDist_nonneg) hd),
      mul_le_mul_of_nonneg_left (min_le_right _ _) L.coe_nonneg⟩
  · intro x hx
    simp only [ψ, Metric.infDist_zero_of_mem hx, min_eq_left hd, mul_zero]
  · intro x hx
    have hb : d ≤ Metric.infDist x A := (Metric.le_infDist hA).2 (fun y hy => hsep x hx y hy)
    simp only [ψ, min_eq_right hb]
  · exact Analysis.Integration.Measure.locallyLipschitzOn_chart_of_distance_bound g hl

end RicciFlow.Geometry.Metric
