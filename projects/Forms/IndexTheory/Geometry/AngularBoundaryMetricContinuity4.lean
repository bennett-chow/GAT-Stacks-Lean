import IndexTheory.Geometry.AngularBoundaryTensorCoordinates4
import IndexTheory.Geometry.AngularBoundaryExpression4
import DifferentialGeometry.Tensor.Multilinear.Bundle.Basis

/-! # Continuity of the actual angular contraction from metric and curvature coefficients

This is the fixed-fiber algebraic bridge from coordinate metric jets to the
constructed angular form. Only the actual Gram coefficients and actual Riemann
tensor coefficients are inputs; the metric volume, its inverse-metric traces,
and the complete angular contraction are derived.
-/
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : Type*} [TopologicalSpace T]

omit [T2Space M] in
/-- Fixed-basis continuity of the actual metric volume evaluation. -/
theorem continuous_metricVolumeFormAt_apply
    (g : T → SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (hG : Continuous (fun t => Matrix.of (fun i j => (g t).inner x (b i) (b j))))
    (v : T → Fin 4 → TangentSpace I x) (hv : Continuous v) :
    Continuous (fun t => metricVolumeFormAt (g t) o x (v t)) := by
  classical
  simp_rw [metricVolumeFormAt_apply_eq_signed_sqrt_det_mul_det (b := b)]
  exact (continuous_const.mul (Real.continuous_sqrt.comp hG.matrix_det)).mul
    (b.continuous_toMatrix.matrix_det.comp hv)

/-- Fixed-basis continuity of the actual double inverse-metric curvature
contraction. Its two inverse Gram factors are derived from the positive metric. -/
theorem continuous_volumeCurvatureTensor_apply
    (g : T → SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (hG : Continuous (fun t => Matrix.of (fun i j => (g t).inner x (b i) (b j))))
    (hRm : Continuous (fun t => metricRm04At (g t) x))
    (v : T → Fin 4 → TangentSpace I x) (hv : Continuous v) :
    Continuous (fun t => volumeCurvatureTensor (g t) o x (v t)) := by
  classical
  let A : T → Matrix (Fin 4) (Fin 4) ℝ :=
    fun t => Matrix.of (fun i j => (g t).inner x (b i) (b j))
  have hinv : Continuous (fun t => (A t)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    apply (continuousAt_matrix_inv (A t) ?_).comp (hG.continuousAt)
    simpa only [Ring.inverse_eq_inv'] using
      (continuousAt_inv₀ (ne_of_gt (basisMetricGram_det_pos (g t) x b)))
  simp_rw [volumeCurvatureTensor_apply_matrix_inv (b := b)]
  apply continuous_finsetSum
  intro j _
  apply continuous_finsetSum
  intro k _
  apply Continuous.mul
  · exact (continuous_apply k).comp ((continuous_apply j).comp hinv)
  · apply continuous_finsetSum
    intro a _
    apply continuous_finsetSum
    intro d _
    apply Continuous.mul
    · exact (continuous_apply d).comp ((continuous_apply a).comp hinv)
    · apply Continuous.mul
      · exact continuous_metricVolumeFormAt_apply g o x b hG
          (fun t => ![v t 0, v t 1, b a, b j]) (by fun_prop)
      · apply TensorMultilinear.continuous_section_apply_base
          (fun _ : T => x) continuous_const (fun t => metricRm04At (g t) x)
          ((FiberBundle.continuous_totalSpaceMk (Tensor0SModel 4 ℝ E)
            (fun y : M => Tensor0SSpace 4 I y) x).comp hRm)
          (fun i t => vec4 (v t 2) (v t 3) (b k) (b d) i)
        intro i
        apply (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) x).comp
        unfold vec4
        split_ifs <;> fun_prop


/-- Continuity of the constructed scalar angular contraction in the actual
metric coefficients, actual curvature tensor and supplied tangent vectors. -/
theorem continuous_boundaryExpression_metric
    (g : T → SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    (b : Basis (Fin 4) ℝ (TangentSpace I x))
    (hG : Continuous (fun t => Matrix.of (fun i j => (g t).inner x (b i) (b j))))
    (hRm : Continuous (fun t => metricRm04At (g t) x))
    (u : T → TangentSpace I x) (theta projection : T → Fin 3 → TangentSpace I x)
    (hu : Continuous u) (htheta : Continuous theta) (hp : Continuous projection) :
    Continuous (fun t => boundaryExpression (metricVolumeFormAt (g t) o x)
      (volumeCurvatureTensor (g t) o x) (u t) (theta t) (projection t)) := by
  have hvol := continuous_metricVolumeFormAt_apply g o x b hG
    (fun t => Matrix.vecCons (u t) (theta t)) (by fun_prop)
  have hcurv (i j k : Fin 3) := continuous_volumeCurvatureTensor_apply g o x b hG hRm
    (fun t => ![u t, theta t i, projection t j, projection t k]) (by fun_prop)
  unfold boundaryExpression
  exact (continuous_const.mul (continuous_const.mul hvol)).add
    (continuous_const.mul (((hcurv 0 1 2).add (hcurv 1 2 0)).add (hcurv 2 0 1)))

end IndexTheory.AngularForm
