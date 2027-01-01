import IndexTheory.Hodge.SmoothHodgeGreen
import IndexTheory.Hodge.ZeroFormPoissonCompatibility

/-! # Scalar Poisson solvability and the canonical zero-mean solution

Compatibility and normalization are imposed on each connected component. The
Green operator is the actual geometrically constructed all-degree operator.
-/
noncomputable section
set_option autoImplicit false
open Manifold MeasureTheory Set DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A function has zero harmonic projection precisely when it has zero mean
on every connected component. -/
theorem smoothHodgeProjection_zeroForm_eq_zero_iff_componentwise_integral_eq_zero
    (g : SmoothRiemannianMetric I M) (f : DifferentialForm I M 0) :
    smoothHodgeProjection g 0 f = 0 ↔ ∀ x₀ : M,
      (∫ x in connectedComponent x₀, toFunction f x
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
  rw [← orthogonal_harmonicZeroForms_iff_componentwise_integral_eq_zero g f]
  constructor
  · intro hP η hη
    have h := smoothHodgeProjection_complement_pairing g 0 f η hη
    simpa only [hP, sub_zero] using h
  · intro horth
    apply Eq.symm
    apply smoothHodgeProjection_unique g 0 f 0 (map_zero _)
    intro η hη
    simpa only [sub_zero] using horth η hη

/-- The scalar Poisson equation is solvable exactly under the componentwise
zero-mean condition; connectedness and positive dimension are unnecessary. -/
theorem poisson_zeroForm_solvable_iff
    (g : SmoothRiemannianMetric I M) (f : DifferentialForm I M 0) :
    (∃ u : DifferentialForm I M 0, metricHodgeLaplacian g 0 u = f) ↔
      ∀ x₀ : M, (∫ x in connectedComponent x₀, toFunction f x
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0 := by
  constructor
  · rintro ⟨u, hu⟩
    exact poisson_zeroForm_componentwise_compatibility g u f hu
  · intro hf
    refine ⟨smoothHodgeGreen g 0 f, ?_⟩
    rw [metricHodgeLaplacian_green,
      (smoothHodgeProjection_zeroForm_eq_zero_iff_componentwise_integral_eq_zero g f).2 hf,
      sub_zero]

/-- The actual scalar Green value has zero mean on each connected component. -/
theorem integral_smoothHodgeGreen_zeroForm_connectedComponent
    (g : SmoothRiemannianMetric I M) (f : DifferentialForm I M 0) (x₀ : M) :
    (∫ x in connectedComponent x₀, toFunction (smoothHodgeGreen g 0 f) x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0 :=
  (smoothHodgeProjection_zeroForm_eq_zero_iff_componentwise_integral_eq_zero g _).1
    (smoothHodgeProjection_green g 0 f) x₀

/-- A compatible scalar Poisson equation has exactly one smooth solution with
zero mean separately on every connected component, namely its Green value. -/
theorem poisson_zeroForm_existsUnique_componentwise_zero_mean
    (g : SmoothRiemannianMetric I M) (f : DifferentialForm I M 0)
    (hf : ∀ x₀ : M, (∫ x in connectedComponent x₀, toFunction f x
      ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0) :
    ∃! u : DifferentialForm I M 0, And (metricHodgeLaplacian g 0 u = f)
      (∀ x₀ : M, (∫ x in connectedComponent x₀, toFunction u x
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (I := I) (M := M) g)) = 0) := by
  have hPf := (smoothHodgeProjection_zeroForm_eq_zero_iff_componentwise_integral_eq_zero g f).2 hf
  refine ⟨smoothHodgeGreen g 0 f, ⟨?_, integral_smoothHodgeGreen_zeroForm_connectedComponent g f⟩, ?_⟩
  · rw [metricHodgeLaplacian_green, hPf, sub_zero]
  · intro u hu
    apply smoothHodgeGreen_unique g 0 f u
    · simpa only [hPf, sub_zero] using hu.1
    · exact (smoothHodgeProjection_zeroForm_eq_zero_iff_componentwise_integral_eq_zero g u).2 hu.2

end IndexTheory
