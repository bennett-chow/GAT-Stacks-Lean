import Continuation.SignatureMetricHodge.MetricHodgeStar

/-! Original metric-volume maps and reversal of the original orientation, including degree zero. -/

noncomputable section

open Bundle DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Reversing the original orientation negates the original metric volume form. -/
theorem metricVolumeFormAt_opposite {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M) :
    metricVolumeFormAt g o.opposite x = -metricVolumeFormAt g o x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Fact (Module.finrank ℝ (TangentSpace I x) = n) :=
    ⟨(show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl).trans
      o.dimension_eq⟩
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (metricVolumeFormAt g o.opposite x).toAlternatingMap =
    -(metricVolumeFormAt g o x).toAlternatingMap
  rw [metricVolumeFormAt_toAlternatingMap, metricVolumeFormAt_toAlternatingMap]
  exact (o.orientation x).volumeForm_neg_orientation

/-- The entire original exterior-volume map is induced by the original metric volume form. -/
theorem metricExteriorVolume_toLinearMap
    (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (Module.finrank ℝ E)) (x : M) :
    (metricExteriorVolume g o x).toLinearMap =
      exteriorPower.alternatingMapLinearEquiv (metricVolumeFormAt g o x).toAlternatingMap := rfl

/-- Reversing orientation negates the original exterior-volume linear map in every dimension. -/
theorem metricExteriorVolume_opposite {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M) :
    (metricExteriorVolume g o.opposite x).toLinearMap =
      -(metricExteriorVolume g o x).toLinearMap := by
  have hn := o.dimension_eq
  subst n
  rw [metricExteriorVolume_toLinearMap g o.opposite x,
    metricExteriorVolume_toLinearMap g o x, metricVolumeFormAt_opposite]
  change exteriorPower.alternatingMapLinearEquiv (-(metricVolumeFormAt g o x).toAlternatingMap) =
    -exteriorPower.alternatingMapLinearEquiv (metricVolumeFormAt g o x).toAlternatingMap
  exact map_neg _ _

/-- The inverse original volume map has the corresponding orientation-reversal law. -/
theorem metricExteriorVolume_opposite_symm {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M) (r : ℝ) :
    (metricExteriorVolume g o.opposite x).symm r = (metricExteriorVolume g o x).symm (-r) := by
  apply (metricExteriorVolume g o.opposite x).injective
  rw [LinearEquiv.apply_symm_apply]
  rw [show metricExteriorVolume g o.opposite x ((metricExteriorVolume g o x).symm (-r)) =
      -metricExteriorVolume g o x ((metricExteriorVolume g o x).symm (-r)) from
    LinearMap.congr_fun (metricExteriorVolume_opposite g o x) _]
  simp only [LinearEquiv.apply_symm_apply, neg_neg]

end IndexTheory
