import IndexTheory.Geometry.SignatureComplex4
import IndexTheory.Hodge.WeylGlue

/-! # Smooth scalar multiplication commutes with the Hodge star -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The Hodge star on one-forms is linear over smooth scalar functions. -/
theorem metricHodgeStarOneForm_smul_function (χ : C^∞⟮I, M; ℝ⟯)
    (α : DifferentialForm I M 1) :
    metricHodgeStarOneForm g o (χ • α) = χ • metricHodgeStarOneForm g o α := by
  apply ContMDiffSection.ext
  intro x
  change metricHodgeStarOneForm g o (χ • α) x = χ x • metricHodgeStarOneForm g o α x
  simp only [metricHodgeStarOneForm_apply]
  rw [show (χ • α) x = χ x • α x from rfl]
  simp only [map_smul]

/-- The Hodge star on zero-forms is linear over smooth scalar functions. -/
theorem metricHodgeStarZeroForm4_smul_function (χ : C^∞⟮I, M; ℝ⟯)
    (α : DifferentialForm I M 0) :
    metricHodgeStarZeroForm4 g o (χ • α) = χ • metricHodgeStarZeroForm4 g o α := by
  apply ContMDiffSection.ext
  intro x
  change metricHodgeStarZeroForm4 g o (χ • α) x = χ x • metricHodgeStarZeroForm4 g o α x
  rw [metricHodgeStarZeroForm4_apply, metricHodgeStarZeroForm4_apply]
  change (χ x * α x ![]) • metricVolumeFormAt g o x = _
  exact mul_smul _ _ _

end IndexTheory
