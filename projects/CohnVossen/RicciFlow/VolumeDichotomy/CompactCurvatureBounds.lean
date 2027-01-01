/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformMetricReference
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Curvature.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

/-! Compact curvature bounds derived from the actual jointly smooth metric. -/
noncomputable section
open Set Filter Function DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Every spatial covariant curvature norm is jointly continuous, without
requiring a Ricci flow equation. -/
theorem curvDerivNormSq_joint_continuousOn_of_joint_metric
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ univ)) (k : ℕ) :
    ContinuousOn (fun z : ℝ × M => curvDerivNormSq k (g z.1) z.2) (J ×ˢ univ) := by
  have hgram := chartGramMatrix_joint_contMDiffOn (I := I) g J hg
  have h := normSq0S_jointContMDiffOn (I := I) g
    (fun t x => nablaKRm04Field (I := I)
      (solutionOfMetric (I := I) (D := RealTimeInterval.univ 0) g) t k x)
    hgram (fun x₀ K _ ht => nablaKRmChartJoint (I := I) g x₀ (hgram x₀) k K ht)
  refine h.continuousOn.congr fun z _ => ?_
  exact curvNormSq_eq (solutionOfMetric (D := RealTimeInterval.univ 0) g) k z.1 z.2

/-- One actual curvature bound works on the entire compact time-space window. -/
theorem exists_compact_curvature_bound
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsCompact J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(g z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ univ)) {C : Set M} (hC : IsCompact C) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ J, ∀ x ∈ C, curvDerivNorm k (g t) x ≤ B := by
  have hc := (curvDerivNormSq_joint_continuousOn_of_joint_metric g hg k).sqrt
  obtain ⟨B,hB⟩ := (hJ.prod hC).exists_bound_of_continuousOn
    (hc.mono (Set.prod_mono Subset.rfl (subset_univ C)))
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro t ht x hx
  exact (le_abs_self _).trans ((hB (t,x) ⟨ht,hx⟩).trans (le_max_right _ _))

/-- The Ricci quadratic form is bounded by the actual full curvature norm. -/
theorem ricciTensor_abs_le_curvature_norm
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    |ricciTensor g x v v| ≤ (Module.finrank ℝ E : ℝ)^2 *
      Real.sqrt (normSq0S g x 4 (metricRm04At g x)) * g.inner x v v := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  have hu : ∀ u : TangentSpace I x, g.inner x u u = 1 →
      |metricRicciAt g x (vec2 u u)| ≤ (Module.finrank ℝ E : ℝ)^2 *
        Real.sqrt (normSq0S g x 4 (metricRm04At g x)) := by
    intro u hu
    have hc := ricci_unitSphere_le_of_componentBound g (metricRicciAt g x) b hb
      (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (fun i j => metricRicciComp_le g b hb i j) u hu
    simp only [Fintype.card_fin] at hc
    change |metricRicciAt g x (vec2 u u)| ≤ (Module.finrank ℝ E : ℝ) *
      ((Module.finrank ℝ E : ℝ) * Real.sqrt (normSq0S g x 4 (metricRm04At g x))) at hc
    simpa only [pow_two, mul_assoc] using hc
  have h := tensor02_quadForm_abs_le_of_unit_bound g (metricRicciAt g x) hu v
  simpa only [metricRicciAt_apply_eq_ricciTensor] using h
end RicciFlow.VolumeDichotomy
