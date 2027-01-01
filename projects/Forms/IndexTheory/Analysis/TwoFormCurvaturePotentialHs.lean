import IndexTheory.Analysis.HomTensorSobolevAction
import IndexTheory.Analysis.TwoFormCurvaturePotentialL2
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCoreL2

/-! # The actual two-form curvature potential on spectral Sobolev spaces

Every Sobolev realization uses the same smooth metric field. Its L² realization
is exactly the previously constructed bounded symmetric zero extension.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] in
private theorem potential_apply_smooth_tensor (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) :
    tensorL2TwoFormCurvaturePotential g (S : TensorL2 0 2 g) =
      (homTensorRSFieldApply g 0 2 2 (metricTensorTwoFormCurvaturePotential g) S :
        TensorL2 0 2 g) := by
  have hS : homTensorRSFieldApply g 0 2 2 (metricTensorTwoFormCurvaturePotential g) S =
      smoothFormToTensor g (smoothTwoFormCurvaturePotential g (smoothTensorAlternatingForm g S)) := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    rfl
  rw [hS]
  have hP := congrArg (fun L : TensorL2 0 2 g →L[ℝ] TensorL2 0 2 g => L S)
    (tensorL2TwoFormCurvaturePotential_projection_right g)
  rw [ContinuousLinearMap.comp_apply, tensorL2AlternatingProjection_coe,
    ← smoothFormToTensor_smoothTensorAlternatingForm g 2 S,
    tensorL2TwoFormCurvaturePotential_smoothFormToTensor] at hP
  exact hP.symm

variable [NeZero (Module.finrank ℝ E)]

/-- The same geometric curvature potential acts at each integer spectral
Sobolev level, with its bound derived from the smooth metric field. -/
def tensorHsTwoFormCurvaturePotential (g : SmoothRiemannianMetric I M) (n : ℕ) :
    TensorHs g 0 2 (n : ℝ) →L[ℝ] TensorHs g 0 2 (n : ℝ) :=
  homTensorRSFieldHs g 2 2 n (metricTensorTwoFormCurvaturePotential g)

/-- Agreement with the actual smooth two-form curvature action. -/
@[simp] theorem tensorHsTwoFormCurvaturePotential_smoothFormToTensor
    (g : SmoothRiemannianMetric I M) (n : ℕ) (α : DifferentialForm I M 2) :
    tensorHsTwoFormCurvaturePotential g n
        (ccTensorToHs g 2 (n : ℝ) (smoothFormToTensor g α)) =
      ccTensorToHs g 2 (n : ℝ) (smoothFormToTensor g (smoothTwoFormCurvaturePotential g α)) := by
  calc
    _ = ccTensorToHs g 2 (n : ℝ)
        (homTensorRSFieldApply g 0 2 2 (metricTensorTwoFormCurvaturePotential g)
          (smoothFormToTensor g α)) :=
      homTensorRSFieldHs_ccTensorToHs g 2 2 n
        (metricTensorTwoFormCurvaturePotential g) (smoothFormToTensor g α)
    _ = _ := by
      congr 1
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      change (smoothFormToTensor g
        (smoothTwoFormCurvaturePotential g
          (smoothTensorAlternatingForm g (smoothFormToTensor g α)))).toSection x = _
      rw [smoothTensorAlternatingForm_smoothFormToTensor]

/-- The completed Sobolev action has the original L² action as its realization. -/
theorem tensorHsTwoFormCurvaturePotential_toL2
    (g : SmoothRiemannianMetric I M) (n : ℕ) :
    (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
        (by positivity : (0 : ℝ) ≤ n)).comp (tensorHsTwoFormCurvaturePotential g n) =
      (tensorL2TwoFormCurvaturePotential g).comp
        (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
          (by positivity : (0 : ℝ) ≤ n)) := by
  ext u
  let J := tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2)
    (by positivity : (0 : ℝ) ≤ n)
  refine (ccToHsLin_dense g 2 (by positivity : (0 : ℝ) ≤ n)).induction_on u ?_ ?_
  · exact isClosed_eq (J.continuous.comp (tensorHsTwoFormCurvaturePotential g n).continuous)
      ((tensorL2TwoFormCurvaturePotential g).continuous.comp J.continuous)
  intro S
  have hcore : tensorHsTwoFormCurvaturePotential g n (ccTensorToHs g 2 (n : ℝ) S) =
      ccTensorToHs g 2 (n : ℝ)
        (homTensorRSFieldApply g 0 2 2 (metricTensorTwoFormCurvaturePotential g) S) :=
    homTensorRSFieldHs_ccTensorToHs g 2 2 n (metricTensorTwoFormCurvaturePotential g) S
  change J (tensorHsTwoFormCurvaturePotential g n (ccTensorToHs g 2 (n : ℝ) S)) =
    tensorL2TwoFormCurvaturePotential g (J (ccTensorToHs g 2 (n : ℝ) S))
  rw [hcore]
  simp only [J, tensorHsToL2_ccTensorToHs, SmoothCcTensor.toL2_apply,
    potential_apply_smooth_tensor]

/-- Sobolev inclusion commutes with the fixed geometric potential. -/
theorem tensorHsInclusion_twoFormCurvaturePotential
    (g : SmoothRiemannianMetric I M) {n m : ℕ} (h : n ≤ m)
    (u : TensorHs g 0 2 (m : ℝ)) :
    tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ))
        (tensorHsTwoFormCurvaturePotential g m u) =
      tensorHsTwoFormCurvaturePotential g n
        (tensorHsInclusion (by exact_mod_cast h : (n : ℝ) ≤ (m : ℝ)) u) :=
  tensorHsInclusion_homTensorRSFieldHs g 2 2 h (metricTensorTwoFormCurvaturePotential g) u

end IndexTheory.Analysis
