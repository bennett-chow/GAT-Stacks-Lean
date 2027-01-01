import IndexTheory.Analysis.HomTensorSobolevAction
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCoreL2

/-! # Completed actions of smooth tensor homomorphisms

The L² action is the completion of the actual smooth action. Its bound comes
from compactness, and every integer Sobolev action realizes this same operator.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private def homTensorFieldLinear (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) :
    SmoothCcTensor g 0 b →ₗ[ℝ] SmoothCcTensor g 0 c where
  toFun := homTensorRSFieldApply g 0 b c Q
  map_add' := by
    intro S T
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    exact map_add (Q x) _ _
  map_smul' := by
    intro a S
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    exact map_smul (Q x) a _

private theorem homTensorField_norm_bound (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) :
    ∃ C : ℝ, ∀ S : SmoothCcTensor g 0 b,
      ‖homTensorRSFieldApply g 0 b c Q S‖ ≤ C * ‖S‖ := by
  obtain ⟨C, _, hC⟩ := exists_homTensorRSFieldApply_jet_bound g 0 b c 0 Q
  refine ⟨C, fun S => ?_⟩
  simpa only [Nat.zero_add, Finset.sum_range_one, iteratedCovGrad_zero] using hC S

private def homTensorFieldCLM (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) :
    SmoothCcTensor g 0 b →L[ℝ] SmoothCcTensor g 0 c :=
  (homTensorFieldLinear g b c Q).mkContinuous (homTensorField_norm_bound g b c Q).choose
    (homTensorField_norm_bound g b c Q).choose_spec

/-- A smooth tensor homomorphism acts boundedly on the actual tensor L² completion. -/
def homTensorRSFieldL2 (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) :
    TensorL2 0 b g →L[ℝ] TensorL2 0 c g :=
  (homTensorFieldCLM g b c Q).completion

/-- The completed action agrees with the given field on every smooth tensor. -/
@[simp] theorem homTensorRSFieldL2_coe (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) (S : SmoothCcTensor g 0 b) :
    homTensorRSFieldL2 g b c Q (S : TensorL2 0 b g) =
      (homTensorRSFieldApply g 0 b c Q S : TensorL2 0 c g) :=
  ContinuousLinearMap.completion_apply_coe (homTensorFieldCLM g b c Q) S

variable [NeZero (Module.finrank ℝ E)]

/-- The Sobolev action and the L² action realize the same geometric field. -/
theorem homTensorRSFieldHs_toL2 (g : SmoothRiemannianMetric I M) (b c n : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) 0 b c I) :
    (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 c)
        (by positivity : (0 : ℝ) ≤ n)).comp (homTensorRSFieldHs g b c n Q) =
      (homTensorRSFieldL2 g b c Q).comp
        (tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 b)
          (by positivity : (0 : ℝ) ≤ n)) := by
  ext u
  let Jb := tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 b)
    (by positivity : (0 : ℝ) ≤ n)
  let Jc := tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 c)
    (by positivity : (0 : ℝ) ≤ n)
  refine (ccToHsLin_dense g b (by positivity : (0 : ℝ) ≤ n)).induction_on u ?_ ?_
  · exact isClosed_eq (Jc.continuous.comp (homTensorRSFieldHs g b c n Q).continuous)
      ((homTensorRSFieldL2 g b c Q).continuous.comp Jb.continuous)
  intro S
  simp only [ContinuousLinearMap.comp_apply, ccToHsLin_apply,
    homTensorRSFieldHs_ccTensorToHs, tensorHsToL2_ccTensorToHs,
    SmoothCcTensor.toL2_apply, homTensorRSFieldL2_coe]

end IndexTheory.Analysis
