/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.RawTensorRegularity
import RicciFlow.Geometry.Metric.AlternatingTensorInner
import RicciFlow.Geometry.Metric.CotangentOrderedWedge
import RicciFlow.Analysis.InnerProductSpace.SimpleExteriorProductBound

/-! # Factorial normalization of the actual ordered cotangent product

Both the raw tensor and covectors use their original topology. The actual
metric is installed only inside the proof. No independence or nonzero
Jacobian is needed, so the bound includes critical points.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators RealInnerProductSpace
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The squared raw tensor norm is bounded by the factorial times the
product of the actual covector energies, with coefficient one. -/
theorem normSq_orderedCotangentForm_le
    (g : SmoothRiemannianMetric I M) (x : M) (l : ℕ)
    (α : Fin l → Tensor0SSpace 1 I x) :
    normSq0S g x l
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
        (orderedCotangentForm x l α).toContinuousMultilinearMap) ≤
      (l.factorial : ℝ) * ∏ i, normSq0S g x 1 (α i) := by
  classical
  have hinner := inner0S_alternating_eq_factorial_mul_exterior_inner g x l
    (orderedCotangentForm x l α) (orderedCotangentForm x l α)
  have htransport := cotangent_ordered_wedge_metric_transport g x
  let DC := cotangentMetricData (I := I) g x
  let DT := (tangentMetricData (I := I) g x).metric
  let : NormedAddCommGroup (Tensor0SSpace 1 I x) := DC.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (Tensor0SSpace 1 I x) := DC.toInnerProductSpaceOfTopology
  let : NormedAddCommGroup (TangentSpace I x) := DT.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) := DT.toInnerProductSpaceOfTopology
  have hnorm := (htransport l α).2.2.2
  rw [(htransport l α).1] at hnorm
  change ‖(exteriorPower.musicalEquiv l).symm (orderedCotangentForm x l α)‖ =
    ‖exteriorPower.ιMulti ℝ l α‖ at hnorm
  have hcov (β : Tensor0SSpace 1 I x) : ‖β‖ ^ 2 = normSq0S g x 1 β := by
    rw [← real_inner_self_eq_norm_sq, normSq0S_eq_inner, inner0S_one_eq_cotangent,
      ← cotangentMetricData_inner]
    rfl
  change inner0S g x l _ _ = (l.factorial : ℝ) *
    inner ℝ ((exteriorPower.musicalEquiv l).symm (orderedCotangentForm x l α))
      ((exteriorPower.musicalEquiv l).symm (orderedCotangentForm x l α)) at hinner
  rw [normSq0S_eq_inner, hinner, real_inner_self_eq_norm_sq, hnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ l.factorial)
  calc
    ‖exteriorPower.ιMulti ℝ l α‖ ^ 2 ≤ (∏ i, ‖α i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (exteriorPower.norm_ιMulti_le_prod_norm l α) 2
    _ = _ := by rw [← Finset.prod_pow]; simp only [hcov]

end RicciFlow.Geometry.Operator
