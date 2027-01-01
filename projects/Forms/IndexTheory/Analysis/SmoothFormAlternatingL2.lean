import IndexTheory.Analysis.AlternatingSobolevProjection
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.DenseSubset

/-! # Smooth forms in the actual alternating L² space -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.L2

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- The canonical smooth-form map into the actual alternating tensor L² range. -/
def smoothFormToAlternatingL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] (tensorL2AlternatingProjection g k).range :=
  (((SmoothCcTensor.toL2 (g := g) (r := 0) (s := k)).toLinearMap).comp
    (smoothFormToTensor g)).codRestrict _ (fun α => by
      refine ⟨(smoothFormToTensor g α : TensorL2 0 k g), ?_⟩
      simp only [tensorL2AlternatingProjection_coe, smoothAlternatingProjection_smoothFormToTensor,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, SmoothCcTensor.toL2_apply])

/-- The range-valued map has precisely the existing tensor L² realization. -/
@[simp] theorem smoothFormToAlternatingL2_coe
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    (smoothFormToAlternatingL2 g k α : TensorL2 0 k g) =
      (smoothFormToTensor g α : TensorL2 0 k g) := rfl

end IndexTheory.Analysis
