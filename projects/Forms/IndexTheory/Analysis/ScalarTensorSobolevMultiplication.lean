import IndexTheory.Analysis.HomTensorSobolevAction
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Scalar
import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections

/-! # Multiplication by a smooth function on tensor Sobolev spaces -/

noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Multiplication by any fixed smooth scalar function is bounded at every nonnegative
integer tensor Sobolev order, uniformly over the tensor being multiplied. -/
theorem exists_scalarSmul_sobolev_bound (g : SmoothRiemannianMetric I M) (s n : ℕ)
    (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 s,
      ‖ccTensorToHs g s (n : ℝ) (scalarSmul g 0 s χ S)‖ ≤
        C * ‖ccTensorToHs g s (n : ℝ) S‖ := by
  let Q : HomTensorRSField (E := E) (M := M) 0 s s I :=
    ⟨fun x => χ x • (ContinuousLinearMap.id ℝ (TensorRSSpace 0 s I x)),
      Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
        (V₁ := fun x : M => TensorRSSpace 0 s I x)
        (V₂ := fun x : M => TensorRSSpace 0 s I x)
        (φ := fun x => χ x • (ContinuousLinearMap.id ℝ (TensorRSSpace 0 s I x)))
        (fun Y => χ.contMDiff.smul_section Y.contMDiff)⟩
  let A := homTensorRSFieldHs g s s n Q
  refine ⟨‖A‖, ContinuousLinearMap.opNorm_nonneg A, fun S => ?_⟩
  have he : homTensorRSFieldApply g 0 s s Q S = scalarSmul g 0 s χ S := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    rw [homTensorRSFieldApply_toSection, scalarSmul_toSection_apply]
    rfl
  have h := A.le_opNorm (ccTensorToHs g s (n : ℝ) S)
  dsimp only [A] at h
  rw [homTensorRSFieldHs_ccTensorToHs, he] at h
  exact h

end IndexTheory.Analysis
