import IndexTheory.Geometry.HodgeStarEndpoints
import IndexTheory.Geometry.SignatureComplex4

/-! # Exact compatibility with the established smooth four-dimensional stars -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The general smooth star is the established map on actual four-dimensional
functions, with equality on the same form spaces. -/
theorem metricHodgeStar_eq_zeroForm4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    metricHodgeStar (show 0+4=4 from rfl) g o = metricHodgeStarZeroForm4 g o := by
  apply LinearMap.ext
  intro α
  apply DFunLike.ext
  intro x
  rw [metricHodgeStar_zero_apply, metricHodgeStarZeroForm4_apply]

/-- Exact compatibility on smooth one-forms in dimension four. -/
theorem metricHodgeStar_eq_oneForm4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    metricHodgeStar (show 1+3=4 from rfl) g o = (metricHodgeStarOneForm g o).toLinearMap := by
  apply LinearMap.ext
  intro α
  apply DFunLike.ext
  intro x
  rfl

/-- Exact compatibility on smooth two-forms in dimension four. -/
theorem metricHodgeStar_eq_twoForm4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    metricHodgeStar (show 2+2=4 from rfl) g o = (metricHodgeStarTwoForm g o).toLinearMap := by
  apply LinearMap.ext
  intro α
  apply DFunLike.ext
  intro x
  rfl

/-- Exact compatibility on smooth three-forms in dimension four. -/
theorem metricHodgeStar_eq_threeForm4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    metricHodgeStar (show 3+1=4 from rfl) g o = (metricHodgeStarThreeForm g o).toLinearMap := by
  apply LinearMap.ext
  intro α
  apply DFunLike.ext
  intro x
  rfl

/-- Exact compatibility at the top-degree endpoint in dimension four. -/
theorem metricHodgeStar_eq_fourForm4 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    metricHodgeStar (show 4+0=4 from rfl) g o = metricHodgeStarFourForm g o := by
  apply LinearMap.ext
  intro α
  apply (metricHodgeStarZeroFormEquiv4 g o).injective
  change metricHodgeStarZeroForm4 g o (metricHodgeStar (show 4+0=4 from rfl) g o α) =
    metricHodgeStarZeroForm4 g o (metricHodgeStarFourForm g o α)
  rw [metricHodgeStarZeroForm4_fourForm, ← metricHodgeStar_eq_zeroForm4,
    metricHodgeStar_sq]
  norm_num

end IndexTheory
