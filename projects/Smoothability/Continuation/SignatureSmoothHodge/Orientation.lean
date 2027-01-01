import Continuation.SignatureSmoothHodge.OddForms

/-! Inverses and orientation reversal for the original smooth Hodge operators. -/
noncomputable section
open Bundle DifferentialGeometry
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

@[simp] theorem metricHodgeStarTwoForm_symm_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    (metricHodgeStarTwoForm g o).symm α = metricHodgeStarTwoForm g o α := rfl

theorem metricHodgeStarTwoForm_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeStarTwoForm g o.opposite α = -metricHodgeStarTwoForm g o α := by
  apply ContMDiffSection.ext
  intro x
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite i j
  apply ContinuousAlternatingMap.ext
  intro v
  change metricHodgeStarTwoForm g o.opposite α x v = -(metricHodgeStarTwoForm g o α x v)
  rw [metricHodgeStarTwoForm_apply_orthonormal g o.opposite α x b.toBasis hb,
    metricHodgeStarTwoForm_apply_orthonormal g o α x b.toBasis hb]
  simp only [metricVolumeFormAt_opposite, ContinuousAlternatingMap.neg_apply, neg_mul,
    Finset.sum_neg_distrib, mul_neg]

theorem metricHodgeStarOneForm_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    metricHodgeStarOneForm g o.opposite α = -metricHodgeStarOneForm g o α := by
  apply ContMDiffSection.ext
  intro x
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite i j
  apply ContinuousAlternatingMap.ext
  intro v
  change metricHodgeStarOneForm g o.opposite α x v = -(metricHodgeStarOneForm g o α x v)
  rw [metricHodgeStarOneForm_apply_orthonormal g o.opposite α x b.toBasis hb,
    metricHodgeStarOneForm_apply_orthonormal g o α x b.toBasis hb]
  simp only [metricVolumeFormAt_opposite, ContinuousAlternatingMap.neg_apply, neg_mul,
    Finset.sum_neg_distrib]

theorem metricHodgeStarThreeForm_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 3) :
    metricHodgeStarThreeForm g o.opposite α = -metricHodgeStarThreeForm g o α := by
  apply ContMDiffSection.ext
  intro x
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite i j
  apply ContinuousAlternatingMap.ext
  intro v
  change metricHodgeStarThreeForm g o.opposite α x v = -(metricHodgeStarThreeForm g o α x v)
  rw [metricHodgeStarThreeForm_apply_orthonormal g o.opposite α x b.toBasis hb,
    metricHodgeStarThreeForm_apply_orthonormal g o α x b.toBasis hb]
  simp only [metricVolumeFormAt_opposite, ContinuousAlternatingMap.neg_apply, neg_mul,
    Finset.sum_neg_distrib, mul_neg]

end IndexTheory
