import IndexTheory.Geometry.MetricGramMatrix
import IndexTheory.Geometry.VolumeCurvatureTensor

/-! # Fixed-basis coordinates for the actual angular curvature contraction

Using an arbitrary fixed basis avoids choosing a metric-dependent orthonormal
frame when the metric varies. The inverse metric appears explicitly in the two
traces, so this expression is suitable for the finite metric two-jet API.
-/

noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

namespace IndexTheory.AngularForm

attribute [local instance] Classical.propDecidable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- Evaluation of the actual four-volume in a fixed basis is the signed square
root Gram density times that basis determinant. -/
theorem metricVolumeFormAt_apply_eq_signed_sqrt_det_mul_det
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x)) (v : Fin 4 → TangentSpace I x) :
    metricVolumeFormAt g o x v =
      (if b.orientation = o.orientation x then (1 : ℝ) else -1) *
        Real.sqrt (Matrix.of (fun i j => g.inner x (b i) (b j))).det * b.det v := by
  classical
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  have h := congrArg (fun A => A v)
    ((metricVolumeFormAt g o x).toAlternatingMap.eq_smul_basis_det b)
  change metricVolumeFormAt g o x v = metricVolumeFormAt g o x b * b.det v at h
  rw [metricVolumeFormAt_apply_basis_eq_signed_sqrt_det] at h
  exact h

omit [T2Space M] in
/-- The orientation sign cancels from the absolute difference of the two actual
metric volume forms. This exact reduction is uniform even when the chosen
fixed chart is negatively oriented. -/
theorem abs_metricVolumeFormAt_sub_apply
    (g h : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x)) (v : Fin 4 → TangentSpace I x) :
    |metricVolumeFormAt g o x v - metricVolumeFormAt h o x v| =
      |Real.sqrt (Matrix.of (fun i j => g.inner x (b i) (b j))).det -
        Real.sqrt (Matrix.of (fun i j => h.inner x (b i) (b j))).det| * |b.det v| := by
  classical
  rw [metricVolumeFormAt_apply_eq_signed_sqrt_det_mul_det g o x b,
    metricVolumeFormAt_apply_eq_signed_sqrt_det_mul_det h o x b]
  have hs : |if b.orientation = o.orientation x then (1 : ℝ) else -1| = 1 := by
    split_ifs <;> norm_num
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, hs, one_mul]

omit [T2Space M] in
private theorem traceFirstTwo_apply_basis {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) (s + 2))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I x)) (ginv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x b ginv) (v : Fin s → TangentSpace I x) :
    metricTraceFirstTwoField g A x v =
      ∑ i, ∑ j, ginv i j * A x (Fin.cons (b i) (Fin.cons (b j) v)) := by
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g b ginv hinv]
  rfl

/-- The actual volume-curvature tensor is the finite double inverse-metric
contraction in any fixed basis. In particular no varying orthonormal basis is
needed to prove continuity in the metric coefficients. -/
theorem volumeCurvatureTensor_apply_basis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ (TangentSpace I x)) (ginv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x b ginv) (v : Fin 4 → TangentSpace I x) :
    volumeCurvatureTensor g o x v =
      ∑ j, ∑ k, ginv j k *
        (∑ a, ∑ d, ginv a d *
          (metricVolumeFormAt g o x ![v 0, v 1, b a, b j] *
            metricRm04At g x (vec4 (v 2) (v 3) (b k) (b d)))) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [volumeCurvatureTensor, traceFirstTwo_apply_basis g x _ b ginv hinv]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [traceFirstTwo_apply_basis g x _ b ginv hinv]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  change Bundle.continuousMultilinearMap.productFun _ _ _ = _
  rw [Bundle.continuousMultilinearMap.product_fun_apply]
  congr 1
  · change metricVolumeForm g o x _ = _
    rw [metricVolumeForm_apply]
    congr 1
    funext i
    fin_cases i <;> rfl

/-- An assumption-free fixed-basis expression of the actual volume-curvature
tensor, using the inverse Gram matrix produced by the given positive metric. -/
theorem volumeCurvatureTensor_apply_matrix_inv
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x)) (v : Fin 4 → TangentSpace I x) :
    let A := Matrix.of (fun i j => g.inner x (b i) (b j))
    volumeCurvatureTensor g o x v =
      ∑ j, ∑ k, A⁻¹ j k *
        (∑ a, ∑ d, A⁻¹ a d *
          (metricVolumeFormAt g o x ![v 0, v 1, b a, b j] *
            metricRm04At g x (vec4 (v 2) (v 3) (b k) (b d)))) := by
  exact volumeCurvatureTensor_apply_basis g o x b _ (metricInverseInBasis_matrix_inv g x b) v

end IndexTheory.AngularForm
