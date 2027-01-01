import Continuation.SignatureHodgePositivity.FormalAdjoint

/-! The involutive Hodge star restricted to the actual smooth harmonic two-forms. -/
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- A smooth two-form is harmonic exactly when its metric Hodge star is harmonic. -/
theorem metricHodgeLaplacianTwoForm_hodgeStar_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o (metricHodgeStarTwoForm g o α) = 0 ↔
      metricHodgeLaplacianTwoForm g o α = 0 := by
  rw [metricHodgeLaplacianTwoForm_hodgeStar]
  exact (metricHodgeStarTwoForm g o).map_eq_zero_iff

/-- The canonical Hodge star restricts to a linear involution of the actual
smooth harmonic two-forms. -/
def metricHodgeStarHarmonicTwoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (metricHodgeLaplacianTwoForm g o).ker ≃ₗ[ℝ]
      (metricHodgeLaplacianTwoForm g o).ker := by
  let S : (metricHodgeLaplacianTwoForm g o).ker →ₗ[ℝ]
      (metricHodgeLaplacianTwoForm g o).ker :=
    ((metricHodgeStarTwoForm g o).toLinearMap.comp
      (metricHodgeLaplacianTwoForm g o).ker.subtype).codRestrict _ (fun α =>
        (metricHodgeLaplacianTwoForm_hodgeStar_eq_zero_iff g o α).mpr α.property)
  exact LinearEquiv.ofInvolutive S (fun α =>
    Subtype.ext (metricHodgeStarTwoForm_apply_twice g o α))

/-- The restricted involution agrees with the geometric star after inclusion. -/
@[simp] theorem metricHodgeStarHarmonicTwoForm_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (metricHodgeLaplacianTwoForm g o).ker) :
    (metricHodgeStarHarmonicTwoForm g o α : DifferentialForm I M 2) =
      metricHodgeStarTwoForm g o α := rfl

@[simp] theorem metricHodgeStarHarmonicTwoForm_apply_twice
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (metricHodgeLaplacianTwoForm g o).ker) :
    metricHodgeStarHarmonicTwoForm g o (metricHodgeStarHarmonicTwoForm g o α) = α :=
  Subtype.ext (metricHodgeStarTwoForm_apply_twice g o α)

@[simp] theorem metricHodgeStarHarmonicTwoForm_symm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (metricHodgeStarHarmonicTwoForm g o).symm = metricHodgeStarHarmonicTwoForm g o := by
  ext α
  rfl

/-- Hodge star preserves the canonical exterior L² pairing on harmonic forms. -/
theorem metricFormL2Inner_hodgeStarHarmonicTwoForm [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : (metricHodgeLaplacianTwoForm g o).ker) :
    metricFormL2Inner g
        (metricHodgeStarHarmonicTwoForm g o α : DifferentialForm I M 2)
        (metricHodgeStarHarmonicTwoForm g o β : DifferentialForm I M 2) =
      metricFormL2Inner g (α : DifferentialForm I M 2) (β : DifferentialForm I M 2) :=
  metricFormL2Inner_hodgeStarTwoForm g o (α : DifferentialForm I M 2)
    (β : DifferentialForm I M 2)

end IndexTheory
