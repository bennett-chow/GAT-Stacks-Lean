import Continuation.SignatureStarEndomorphism.Endomorphism

/-! Involution, orientation reversal and zero trace of the original smooth Hodge endomorphism. -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.HomConnectionGen
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- Composing the original star endomorphism with itself is the identity in every fiber. -/
theorem metricHodgeStarTwoFormEndomorphism_comp_self
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    (metricHodgeStarTwoFormEndomorphism g o x).comp
      (metricHodgeStarTwoFormEndomorphism g o x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) := by
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨α, hα⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x a
  change metricHodgeStarTwoFormEndomorphism g o x
    (metricHodgeStarTwoFormEndomorphism g o x a) = a
  rw [← hα, metricHodgeStarTwoFormEndomorphism_apply_section,
    metricHodgeStarTwoFormEndomorphism_apply_section, metricHodgeStarTwoForm_apply_twice]

/-- Reversing the original orientation negates the actual smooth star endomorphism. -/
theorem metricHodgeStarTwoFormEndomorphism_opposite
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    metricHodgeStarTwoFormEndomorphism g o.opposite =
      -metricHodgeStarTwoFormEndomorphism g o := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨α, hα⟩ := ContMDiffSection.exists_eq_at (I := I)
    (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (n := (⊤ : ℕ∞)) x a
  change metricHodgeStarTwoFormEndomorphism g o.opposite x a =
    -(metricHodgeStarTwoFormEndomorphism g o x a)
  rw [← hα, metricHodgeStarTwoFormEndomorphism_apply_section,
    metricHodgeStarTwoFormEndomorphism_apply_section, metricHodgeStarTwoForm_opposite]
  rfl

/-- The metric star endomorphism of two-forms has zero trace in every fiber. -/
theorem metricHodgeStarTwoFormEndomorphism_trace_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (metricHodgeStarTwoFormEndomorphism g o x).toLinearMap = 0 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  exact (LinearMap.trace_conj'
    (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    (exteriorPower.musicalEquiv 2).toLinearEquiv).trans (metric_hodgeStar_trace_eq_zero g o x)

end IndexTheory
