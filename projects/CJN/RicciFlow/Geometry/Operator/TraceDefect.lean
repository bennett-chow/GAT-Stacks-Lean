/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.JetRegularity
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula

/-! The actual Laplacian defect is controlled by the shifted tensor Hessian. -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual metric trace has operator norm at most the square root of dimension. -/
theorem metricTrace_sq_le_dimension_normSq (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 2 I x) :
    (metricTracePair0SAt g A) ^ 2 ≤ (Module.finrank ℝ E : ℝ) * normSq0S g x 2 A := by
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have h := metricTracePair0SAt_sq_le_card_mul_normSq0S g basis
    (fun i j => if i = j then (1 : ℝ) else 0)
    (metricInverseInBasis_of_orthonormal g basis hON) A
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := by
    have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact mem_chart_source H x
    exact ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x hx).finrank_eq
  simpa only [Fintype.card_fin, hdim] using h

/-- The trace of the shifted Hessian is exactly the shifted actual Laplacian. -/
theorem trace_hessian_sub_metric [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a : ℝ) (x : M) :
    metricTracePair0SAt g (hessTensorAt g f x - a • metricTensor0S g x) =
      laplacian (LeviCivita g) g f x - a * (Module.finrank ℝ E : ℝ) := by
  have ht := lap_eq_hess_on g isOpen_univ hf.contMDiffOn (mem_univ x)
  unfold metricTracePair0SAt
  rw [inner0S_sub_right, inner0S_smul_right]
  change metricTracePair0SAt g (hessTensorAt g f x) -
    a * metricTracePair0SAt g (metricTensor0S g x) = _
  rw [metricTracePair0SAt_metric, ← ht]

/-- The squared Laplacian forcing is bounded by dimension times the actual
Hessian-defect energy, for every scalar metric offset. -/
theorem laplacian_defect_sq_le [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a : ℝ) (x : M) :
    (laplacian (LeviCivita g) g f x - a * (Module.finrank ℝ E : ℝ)) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        normSq0S g x 2 (hessTensorAt g f x - a • metricTensor0S g x) := by
  rw [← trace_hessian_sub_metric g hf a x]
  exact metricTrace_sq_le_dimension_normSq g x _

end RicciFlow.Geometry.Operator
