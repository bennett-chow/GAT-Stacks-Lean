import IndexTheory.Algebra.ExteriorHodgeWedgePairing
import IndexTheory.Geometry.MetricHodgeStarIdentities

/-! # The actual pointwise wedge-star pairing in arbitrary degrees -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators RealInnerProductSpace
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem wedge_metricExteriorVolume_cast {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M)
    (v : Fin n → TangentSpace I x) :
    (o.dimension_eq.symm ▸ (metricExteriorVolume g o x).toLinearMap)
      (exteriorPower.ιMulti ℝ n v) = metricVolumeFormAt g o x v := by
  have hn := o.dimension_eq
  subst n
  exact metricExteriorVolume_ιMulti g o x v

/-- The actual metric Hodge star satisfies the classical wedge pairing with the
actual metric volume and the exterior metric, including all endpoint degrees. -/
theorem wedge_metricHodgeStarAt {k l : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (k+l)) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    ContinuousAlternatingMap.wedgeProduct α (metricHodgeStarAt rfl g o x β)
      (ContinuousLinearMap.mul ℝ ℝ) =
        metricExteriorInnerAt g x α β • metricVolumeFormAt g o x := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have hB : Function.Bijective (innerₗ (TangentSpace I x)) := by
    have hi : Function.Injective (innerₗ (TangentSpace I x)) := by
      intro u v h
      apply ext_inner_right ℝ
      intro w
      exact congrArg (fun f : TangentSpace I x →ₗ[ℝ] ℝ => f w) h
    exact (LinearMap.IsPerfPair.of_injective hi (by simpa using hi)).bijective_left
  have hn : ‖(metricExteriorVolume g o x).toLinearMap.toContinuousLinearMap‖ = 1 := by
    rw [exteriorPower.norm_volume_eq_norm_apply_topVector (stdOrthonormalBasis ℝ _)]
    exact norm_metricExteriorVolume_topVector g o x _
  change ContinuousAlternatingMap.wedgeProduct α
    (exteriorPower.musicalEquiv l
      (exteriorPower.hodgeStar (innerₗ (TangentSpace I x)) hB
        (metricExteriorVolume g o x) o.dimension_eq.symm
        ((exteriorPower.musicalEquiv k).symm β))) (ContinuousLinearMap.mul ℝ ℝ) =
    ⟪(exteriorPower.musicalEquiv k).symm α,
      (exteriorPower.musicalEquiv k).symm β⟫ • metricVolumeFormAt g o x
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    exteriorPower.musical_wedge_hodgeStar_eq_inner_volume hB
      (metricExteriorVolume g o x) hn o.dimension_eq.symm
      (metricVolumeFormAt g o x) (wedge_metricExteriorVolume_cast g o x)
      ((exteriorPower.musicalEquiv k).symm α) ((exteriorPower.musicalEquiv k).symm β)

end IndexTheory
