import IndexTheory.Hodge.SmoothHodgeTheorem
import IndexTheory.Hodge.HarmonicTwoFormRepresentatives
import IndexTheory.Hodge.SmoothHodgeDecompositionTwoForm
import IndexTheory.Geometry.HodgeOperatorFourDimensionalCompatibility

/-! # Exact compatibility with the established four-dimensional two-form theory -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
open Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The all-degree canonical class map recovers the existing two-form class map
on the same actual form, using the proved equality of the differential Laplacians. -/
theorem harmonicFormToDeRham_eq_twoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (h : (metricHodgeLaplacianTwoForm g o).ker) :
    harmonicFormToDeRham g 2
      ⟨(h : DifferentialForm I M 2), by
        rw [metricHodgeLaplacian_eq_twoForm g o]
        exact h.property⟩ = harmonicTwoFormToDeRham g o h := by
  change closedFormToDeRham 2 _ = closedFormToDeRham 2 _
  apply congrArg (closedFormToDeRham 2)
  apply Subtype.ext
  rfl

/-- The all-degree harmonic projection is exactly the established four-dimensional
projection on the same smooth two-form space. -/
theorem smoothHodgeProjection_eq_twoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    smoothHodgeProjection g 2 = smoothTwoFormCurvatureKernelProjection g := by
  apply LinearMap.ext
  intro α
  symm
  apply smoothHodgeProjection_unique g 2 α (smoothTwoFormCurvatureKernelProjection g α)
  · rw [metricHodgeLaplacian_eq_twoForm g o]
    exact metricHodgeLaplacianTwoForm_smoothProjection g o α
  · intro η hη
    apply smoothTwoFormCurvatureKernelProjection_residual_orthogonal g o α η
    rw [← metricHodgeLaplacian_eq_twoForm g o]
    exact hη

/-- The actual all-degree Green operator specializes to the established smooth
two-form Green operator, independently of their analytic constructions. -/
theorem smoothHodgeGreen_eq_twoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    smoothHodgeGreen g 2 = smoothTwoFormCurvatureGreen g := by
  apply LinearMap.ext
  intro α
  symm
  apply smoothHodgeGreen_unique g 2 α (smoothTwoFormCurvatureGreen g α)
  · rw [metricHodgeLaplacian_eq_twoForm g o, smoothHodgeProjection_eq_twoForm g o]
    exact metricHodgeLaplacianTwoForm_smoothGreen g o α
  · rw [smoothHodgeProjection_eq_twoForm g o]
    exact smoothTwoFormCurvatureKernelProjection_green g α

/-- The forward all-degree Hodge equivalence specializes to the existing
four-dimensional equivalence on the same harmonic form. -/
theorem harmonicFormDeRhamEquiv_eq_twoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (h : (metricHodgeLaplacianTwoForm g o).ker) :
    harmonicFormDeRhamEquiv g 2
      ⟨(h : DifferentialForm I M 2), by
        rw [metricHodgeLaplacian_eq_twoForm g o]
        exact h.property⟩ = harmonicTwoFormDeRhamEquiv g o h := by
  rw [harmonicFormDeRhamEquiv_apply, harmonicTwoFormDeRhamEquiv_apply]
  exact harmonicFormToDeRham_eq_twoForm g o h

/-- The inverse general and four-dimensional Hodge equivalences return precisely
the same actual smooth form for every existing de Rham class. -/
theorem harmonicFormDeRhamEquiv_symm_eq_twoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (c : deRhamCohomology (IM := I) (M := M) 2) :
    (((harmonicFormDeRhamEquiv g 2).symm c) : DifferentialForm I M 2) =
      (((harmonicTwoFormDeRhamEquiv g o).symm c) : DifferentialForm I M 2) := by
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 2 c
  rw [harmonicFormDeRhamEquiv_symm_closedFormToDeRham,
    harmonicTwoFormDeRhamEquiv_symm_closedFormToDeRham]
  change smoothHodgeProjection g 2 α = smoothTwoFormCurvatureKernelProjection g α
  rw [smoothHodgeProjection_eq_twoForm g o]

end IndexTheory
