import IndexTheory.Tensor.AlternatingKernel
import IndexTheory.Geometry.UnitSphereConnection
import IndexTheory.Integration.MetricVolumeForm

noncomputable section

open Bundle Manifold Module DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)

/-- Four tautological derivatives lie in the three-dimensional orthogonal
complement of the actual unit section, so their metric volume vanishes. -/
theorem metricVolume_tautologicalCovariantDerivative_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (X : Fin 4 → TangentSpace SModel p) :
    metricVolumeFormAt g o (base p) (fun i => tautologicalCovariantDerivative g p (X i)) = 0 := by
  let f : TangentSpace I (base p) →ₗ[ℝ] ℝ := (g.inner (base p) (vec p)).toLinearMap
  have hf : f ≠ 0 := by
    intro h
    have hh := congrArg (fun L : TangentSpace I (base p) →ₗ[ℝ] ℝ => L (vec p)) h
    change g.inner (base p) (vec p) (vec p) = 0 at hh
    have hunit : g.inner (base p) (vec p) (vec p) = 1 := p.2
    rw [hunit] at hh
    norm_num at hh
  apply ContinuousAlternatingMap.apply_eq_zero_of_common_kernel o.dimension_eq _ _ f hf
  exact fun i => tautologicalCovariantDerivative_orthogonal g p (X i)

end IndexTheory.AngularForm
