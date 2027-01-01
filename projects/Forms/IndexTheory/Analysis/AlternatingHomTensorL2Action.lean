import IndexTheory.Analysis.HomTensorL2Action
import IndexTheory.Analysis.AlternatingSobolevProjection
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle

/-! # Symmetric smooth tensor fields on alternating L² tensors

Pointwise symmetry and commutation with smooth alternation pass to the actual
completed action. The range restriction carries its canonical realization law.
-/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.TensorRSRiemannianBundle

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (k : ℕ)

/-- Pointwise metric symmetry of the smooth field gives symmetry of its actual
L² completion, without an orientation hypothesis. -/
theorem homTensorRSFieldL2_isSymmetric
    (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
    (hQ : ∀ (x : M) (v w : TensorRSSpace 0 k I x),
      tensorRSRiemannianInnerCLM g 0 k x (Q x v) w =
        tensorRSRiemannianInnerCLM g 0 k x v (Q x w)) :
    (homTensorRSFieldL2 g k k Q).IsSymmetric := by
  intro u v
  refine UniformSpace.Completion.induction_on₂ u v ?_ ?_
  · exact isClosed_eq
      (((homTensorRSFieldL2 g k k Q).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((homTensorRSFieldL2 g k k Q).continuous.comp continuous_snd))
  · intro S T
    simp only [ContinuousLinearMap.coe_coe, homTensorRSFieldL2_coe,
      UniformSpace.Completion.inner_coe]
    rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
    unfold tensorL2Inner
    apply integral_congr_ae
    filter_upwards [] with x
    exact hQ x (S.toSection x) (T.toSection x)

/-- Commutation of the actual smooth action with alternation persists in L². -/
theorem homTensorRSFieldL2_alternatingProjection
    (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
    (hQ : ∀ S : SmoothCcTensor g 0 k,
      smoothAlternatingProjection g k (homTensorRSFieldApply g 0 k k Q S) =
        homTensorRSFieldApply g 0 k k Q (smoothAlternatingProjection g k S)) :
    (tensorL2AlternatingProjection g k).comp (homTensorRSFieldL2 g k k Q) =
      (homTensorRSFieldL2 g k k Q).comp (tensorL2AlternatingProjection g k) := by
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((tensorL2AlternatingProjection g k).continuous.comp
        (homTensorRSFieldL2 g k k Q).continuous)
      ((homTensorRSFieldL2 g k k Q).continuous.comp
        (tensorL2AlternatingProjection g k).continuous)
  | ih S =>
    simp only [ContinuousLinearMap.comp_apply, homTensorRSFieldL2_coe,
      tensorL2AlternatingProjection_coe, hQ]

private theorem homTensorRSFieldL2_mapsTo
    (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
    (hQ : ∀ S : SmoothCcTensor g 0 k,
      smoothAlternatingProjection g k (homTensorRSFieldApply g 0 k k Q S) =
        homTensorRSFieldApply g 0 k k Q (smoothAlternatingProjection g k S)) :
    ∀ u ∈ (tensorL2AlternatingProjection g k).range,
      homTensorRSFieldL2 g k k Q u ∈ (tensorL2AlternatingProjection g k).range := by
  rintro u ⟨v, rfl⟩
  refine ⟨homTensorRSFieldL2 g k k Q v, ?_⟩
  exact congrArg (fun L => L v) (homTensorRSFieldL2_alternatingProjection g k Q hQ)

/-- The actual L² field action restricted to its invariant alternating range. -/
def alternatingHomTensorRSFieldL2
    (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
    (hQ : ∀ S : SmoothCcTensor g 0 k,
      smoothAlternatingProjection g k (homTensorRSFieldApply g 0 k k Q S) =
        homTensorRSFieldApply g 0 k k Q (smoothAlternatingProjection g k S)) :
    (tensorL2AlternatingProjection g k).range →L[ℝ]
      (tensorL2AlternatingProjection g k).range :=
  (homTensorRSFieldL2 g k k Q).restrict (homTensorRSFieldL2_mapsTo g k Q hQ)

/-- The restriction realizes exactly the original tensor L² field action. -/
@[simp] theorem alternatingHomTensorRSFieldL2_coe
    (Q : HomTensorRSField (E := E) (M := M) 0 k k I)
    (hQ : ∀ S : SmoothCcTensor g 0 k,
      smoothAlternatingProjection g k (homTensorRSFieldApply g 0 k k Q S) =
        homTensorRSFieldApply g 0 k k Q (smoothAlternatingProjection g k S))
    (u : (tensorL2AlternatingProjection g k).range) :
    (alternatingHomTensorRSFieldL2 g k Q hQ u : TensorL2 0 k g) =
      homTensorRSFieldL2 g k k Q (u : TensorL2 0 k g) := rfl

end IndexTheory.Analysis
