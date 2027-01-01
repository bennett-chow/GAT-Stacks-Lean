import Continuation.SignatureSmoothHodge.Orientation
import Continuation.SignatureSmoothHodge.ExteriorAlgebra

/-! The original metric codifferentials and Hodge Laplacian on smooth forms. -/

noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The codifferential on smooth two-forms in dimension four, with the exterior
normalization: `δ₂ = - *₃ d₂ *₂`. -/
def metricCodifferentialTwoForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 1 :=
  -((metricHodgeStarThreeForm g o).toLinearMap.comp
    ((exteriorDerivativeLinearMap (IM := I) (M := M) 2).comp
      (metricHodgeStarTwoForm g o).toLinearMap))

/-- The codifferential on smooth three-forms in dimension four, with the exterior
normalization: `δ₃ = - *₂ d₁ *₃`. -/
def metricCodifferentialThreeForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 3 →ₗ[ℝ] DifferentialForm I M 2 :=
  -((metricHodgeStarTwoForm g o).toLinearMap.comp
    ((exteriorDerivativeLinearMap (IM := I) (M := M) 1).comp
      (metricHodgeStarThreeForm g o).toLinearMap))

/-- The geometric Hodge Laplacian on smooth two-forms, defined by the actual
exterior derivative and metric codifferential as `d₁δ₂ + δ₃d₂`. -/
def metricHodgeLaplacianTwoForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 :=
  (exteriorDerivativeLinearMap (IM := I) (M := M) 1).comp (metricCodifferentialTwoForm g o) +
    (metricCodifferentialThreeForm g o).comp (exteriorDerivativeLinearMap (IM := I) (M := M) 2)

theorem metricCodifferentialTwoForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricCodifferentialTwoForm g o α =
      -metricHodgeStarThreeForm g o (exteriorDerivative (metricHodgeStarTwoForm g o α)) := rfl

theorem metricCodifferentialThreeForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    metricCodifferentialThreeForm g o α =
      -metricHodgeStarTwoForm g o (exteriorDerivative (metricHodgeStarThreeForm g o α)) := rfl

theorem metricHodgeLaplacianTwoForm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o α = exteriorDerivative (metricCodifferentialTwoForm g o α) +
      metricCodifferentialThreeForm g o (exteriorDerivative α) := rfl

@[simp] theorem metricCodifferentialTwoForm_threeForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    metricCodifferentialTwoForm g o (metricCodifferentialThreeForm g o α) = 0 := by
  rw [metricCodifferentialThreeForm_apply, map_neg, metricCodifferentialTwoForm_apply,
    metricHodgeStarTwoForm_apply_twice, exteriorDerivative_sq, map_zero, neg_zero, neg_zero]

/-- Applying the codifferential to a starred two-form gives minus star of its
exterior derivative. -/
theorem metricCodifferentialTwoForm_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricCodifferentialTwoForm g o (metricHodgeStarTwoForm g o α) =
      -metricHodgeStarThreeForm g o (exteriorDerivative α) := by
  rw [metricCodifferentialTwoForm_apply, metricHodgeStarTwoForm_apply_twice]

/-- The codifferential of a starred one-form is star of its exterior derivative. -/
theorem metricCodifferentialThreeForm_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    metricCodifferentialThreeForm g o (metricHodgeStarOneForm g o α) =
      metricHodgeStarTwoForm g o (exteriorDerivative α) := by
  rw [metricCodifferentialThreeForm_apply, metricHodgeStarThreeForm_oneForm]
  change -metricHodgeStarTwoForm g o (exteriorDerivativeLinearMap 1 (-α)) = _
  rw [map_neg, map_neg, neg_neg]
  rfl

/-- Star of the codifferential of a two-form is the exterior derivative of star. -/
theorem metricHodgeStarOneForm_codifferential
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeStarOneForm g o (metricCodifferentialTwoForm g o α) =
      exteriorDerivative (metricHodgeStarTwoForm g o α) := by
  rw [metricCodifferentialTwoForm_apply, map_neg, metricHodgeStarOneForm_threeForm, neg_neg]

/-- Star of the codifferential of a three-form is minus the exterior derivative
of star. -/
theorem metricHodgeStarTwoForm_codifferential
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    metricHodgeStarTwoForm g o (metricCodifferentialThreeForm g o α) =
      -exteriorDerivative (metricHodgeStarThreeForm g o α) := by
  rw [metricCodifferentialThreeForm_apply, map_neg, metricHodgeStarTwoForm_apply_twice]

/-- The actual Hodge Laplacian on smooth two-forms commutes with the metric Hodge
star on every oriented boundaryless Riemannian four-manifold. -/
theorem metricHodgeLaplacianTwoForm_hodgeStar
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o (metricHodgeStarTwoForm g o α) =
      metricHodgeStarTwoForm g o (metricHodgeLaplacianTwoForm g o α) := by
  rw [metricHodgeLaplacianTwoForm_apply, metricHodgeLaplacianTwoForm_apply, map_add,
    metricCodifferentialTwoForm_hodgeStar, metricHodgeStarTwoForm_codifferential]
  rw [metricCodifferentialThreeForm_apply, metricCodifferentialTwoForm_apply]
  change exteriorDerivativeLinearMap 1 (-metricHodgeStarThreeForm g o (exteriorDerivative α)) +
    -metricHodgeStarTwoForm g o
      (exteriorDerivative (metricHodgeStarThreeForm g o
        (exteriorDerivative (metricHodgeStarTwoForm g o α)))) =
    metricHodgeStarTwoForm g o (exteriorDerivativeLinearMap 1
      (-metricHodgeStarThreeForm g o (exteriorDerivative (metricHodgeStarTwoForm g o α)))) + _
  rw [map_neg, map_neg, map_neg]
  exact add_comm _ _

/-- Reversing orientation leaves the actual codifferential on two-forms unchanged. -/
theorem metricCodifferentialTwoForm_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricCodifferentialTwoForm g o.opposite α = metricCodifferentialTwoForm g o α := by
  rw [metricCodifferentialTwoForm_apply, metricCodifferentialTwoForm_apply,
    metricHodgeStarTwoForm_opposite, metricHodgeStarThreeForm_opposite]
  change -(-metricHodgeStarThreeForm g o
    (exteriorDerivativeLinearMap 2 (-metricHodgeStarTwoForm g o α))) = _
  rw [map_neg, map_neg, neg_neg]
  rfl

/-- Reversing orientation leaves the actual codifferential on three-forms unchanged. -/
theorem metricCodifferentialThreeForm_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    metricCodifferentialThreeForm g o.opposite α = metricCodifferentialThreeForm g o α := by
  rw [metricCodifferentialThreeForm_apply, metricCodifferentialThreeForm_apply,
    metricHodgeStarThreeForm_opposite, metricHodgeStarTwoForm_opposite]
  change -(-metricHodgeStarTwoForm g o
    (exteriorDerivativeLinearMap 1 (-metricHodgeStarThreeForm g o α))) = _
  rw [map_neg, map_neg, neg_neg]
  rfl

/-- The actual Hodge Laplacian on two-forms is independent of orientation reversal. -/
theorem metricHodgeLaplacianTwoForm_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o.opposite α = metricHodgeLaplacianTwoForm g o α := by
  rw [metricHodgeLaplacianTwoForm_apply, metricHodgeLaplacianTwoForm_apply,
    metricCodifferentialTwoForm_opposite, metricCodifferentialThreeForm_opposite]

end IndexTheory
