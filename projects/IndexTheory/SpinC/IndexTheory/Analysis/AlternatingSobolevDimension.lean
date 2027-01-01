import IndexTheory.Analysis.AlternatingSobolevProjection
import IndexTheory.Tensor.TopFormClosed

/-! # Alternating Sobolev spaces above the dimension

The canonical projections vanish when their degree exceeds the model dimension,
so the completed alternating spaces retain the endpoints of the smooth complex.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (k : ℕ)

omit [I.Boundaryless] in
private theorem smoothAlternatingProjection_zero_of_finrank_lt
    (hk : Module.finrank ℝ E < k) (S : SmoothCcTensor g 0 k) :
    smoothAlternatingProjection g k S = 0 := by
  rw [← smoothFormToTensor_smoothTensorAlternatingForm,
    DifferentialForm.eq_zero_of_finrank_lt (smoothTensorAlternatingForm g S) hk, map_zero]

omit [I.Boundaryless] in
/-- Completed alternating L² tensors vanish above the dimension. -/
theorem tensorL2AlternatingProjection_eq_zero_of_finrank_lt
    (hk : Module.finrank ℝ E < k) : tensorL2AlternatingProjection g k = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change tensorL2AlternatingProjection g k u = 0
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (tensorL2AlternatingProjection g k).continuous continuous_const
  | ih S =>
    rw [tensorL2AlternatingProjection_coe,
      smoothAlternatingProjection_zero_of_finrank_lt g k hk,
      UniformSpace.Completion.coe_zero]

/-- Completed alternating H¹ tensors vanish above the dimension. -/
theorem tensorH1AlternatingProjection_eq_zero_of_finrank_lt
    (hk : Module.finrank ℝ E < k) : tensorH1AlternatingProjection g k = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change tensorH1AlternatingProjection g k u = 0
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (tensorH1AlternatingProjection g k).continuous continuous_const
  | ih S =>
    have hs : smoothAlternatingH1Projection g k S = 0 := by
      apply SmoothCcTensorH1.ext
      rw [smoothAlternatingH1Projection_toCcTensor,
        smoothAlternatingProjection_zero_of_finrank_lt g k hk]
      rfl
    rw [tensorH1AlternatingProjection_coe, hs, UniformSpace.Completion.coe_zero]

end IndexTheory.Analysis
