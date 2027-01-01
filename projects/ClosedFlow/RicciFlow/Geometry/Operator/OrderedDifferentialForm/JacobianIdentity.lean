/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.CotangentNorm
import RicciFlow.Geometry.Operator.CotangentExteriorPrefixNorm
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarJacobianBounds

/-! # The original differential two-form is the actual coarea Jacobian

The identity includes critical points. Both the raw tensor normalization and
the spatial Gram matrix use the same original metric and coordinate fields.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Matrix
namespace RicciFlow.Geometry.Operator
section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact factorial normalization for the original ordered differentials,
with no independence or smoothness hypothesis. -/
theorem normSq_ordered_differentials_eq_factorial_gram
    (g : SmoothRiemannianMetric I M) {l : ℕ} (f : Fin l → M → ℝ) (x : M) :
    normSq0S g x l ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) l x).symm
      (orderedCotangentForm x l
        (fun i => differential1FormFun (I := I) (f i) x)).toContinuousMultilinearMap) =
      (l.factorial : ℝ) * (Matrix.of (fun i j : Fin l =>
        g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x))).det := by
  let α (i : Fin l) := differential1FormFun (I := I) (f i) x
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
  have hgram : Matrix.gram ℝ α = Matrix.of (fun i j : Fin l =>
      g.inner x (gradientFun g (f i) x) (gradientFun g (f j) x)) := by
    ext i j
    exact (differential1FormFun_sharp_inner_apply g (f i) (f j) x).2.1
  change inner0S g x l _ _ = (l.factorial : ℝ) *
    inner ℝ ((exteriorPower.musicalEquiv l).symm (orderedCotangentForm x l α))
      ((exteriorPower.musicalEquiv l).symm (orderedCotangentForm x l α)) at hinner
  rw [normSq0S_eq_inner, hinner, real_inner_self_eq_norm_sq, hnorm,
    ← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self, hgram]

end General

section Spatial
variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The normalized actual ordered two-form energy is the determinant of the
same spatial Gram used by scalar coarea, also at critical points. -/
theorem orderedDifferentialTensor_two_normSq_eq_spatialGram
    (g : SmoothRiemannianMetric I M) (f : Fin 2 → ℝ → M → ℝ) (t : ℝ) (x : M) :
    normSq0S g x 2 (orderedDifferentialTensor f t x) / 2 =
      (spatialTwoScalarGram g (f 0 t) (f 1 t) x).det := by
  have hh := normSq_ordered_differentials_eq_factorial_gram g (fun i => f i t) x
  change normSq0S g x 2 (orderedDifferentialTensor f t x) = _ at hh
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hh
  rw [hh]
  have hmatrix : Matrix.of (fun i j : Fin 2 =>
      g.inner x (gradientFun g (f i t) x) (gradientFun g (f j t) x)) =
      spatialTwoScalarGram g (f 0 t) (f 1 t) x := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hmatrix]
  ring

end Spatial
end RicciFlow.Geometry.Operator
