import IndexTheory.Analysis.HodgeLaplacianTwoFormGreen
import IndexTheory.Analysis.TwoFormCurvatureGreenRegularity

/-! # The smooth Hodge Green identities in degree two

The smooth maps realize the same closed L² operator and Green map. Their exact
realization laws transfer its kernel and inverse identities to smooth forms.
-/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff
open IndexTheory.Analysis

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private theorem hodge_zero_of_projection_realization
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : DifferentialForm I M 2)
    (hβ : smoothFormToAlternatingL2 g 2 β =
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
          (smoothFormToAlternatingL2 g 2 α)) :
    metricHodgeLaplacianTwoForm g o β = 0 := by
  have hmem : smoothFormToAlternatingL2 g 2 β ∈ (hodgeLaplacianTwoFormL2 g).ker := by
    rw [hodgeLaplacianTwoFormL2_ker, hβ]
    exact Submodule.starProjection_apply_mem _ _
  have hz := (LinearPMap.coe_mem_ker_iff (f := hodgeLaplacianTwoFormL2 g)
    (x := ⟨smoothFormToAlternatingL2 g 2 β,
      smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o β⟩)).mp hmem
  apply smoothFormToAlternatingL2_injective g 2
  rw [map_zero, ← hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o β]
  exact hz

private theorem hodge_green_of_realizations
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β η : DifferentialForm I M 2)
    (hβ : smoothFormToAlternatingL2 g 2 β =
      twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α))
    (hη : smoothFormToAlternatingL2 g 2 η =
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
          (smoothFormToAlternatingL2 g 2 α)) :
    metricHodgeLaplacianTwoForm g o β = α - η := by
  have harg :
      (⟨smoothFormToAlternatingL2 g 2 β,
        smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o β⟩ :
          (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨twoFormCurvatureGreen g (smoothFormToAlternatingL2 g 2 α),
        twoFormCurvatureGreen_mem_hodgeLaplacianTwoFormL2_domain g
          (smoothFormToAlternatingL2 g 2 α)⟩ := Subtype.ext hβ
  apply smoothFormToAlternatingL2_injective g 2
  rw [map_sub, hη, ← hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o β, harg]
  exact hodgeLaplacianTwoFormL2_twoFormCurvatureGreen g _

private theorem green_hodge_of_realizations
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β η : DifferentialForm I M 2)
    (hβ : smoothFormToAlternatingL2 g 2 β =
      twoFormCurvatureGreen g
        (smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α)))
    (hη : smoothFormToAlternatingL2 g 2 η =
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹).starProjection
          (smoothFormToAlternatingL2 g 2 α)) :
    β = α - η := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [hβ, map_sub, hη, ← hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2 g o α]
  exact twoFormCurvatureGreen_hodgeLaplacianTwoFormL2 g
    ⟨smoothFormToAlternatingL2 g 2 α,
      smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o α⟩

/-- The canonical smooth kernel projection takes values in the actual harmonic
space of the differential Hodge Laplacian. -/
theorem metricHodgeLaplacianTwoForm_smoothProjection
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o (smoothTwoFormCurvatureKernelProjection g α) = 0 :=
  hodge_zero_of_projection_realization g o α _
    (smoothTwoFormCurvatureKernelProjection_toL2 g α)

/-- The actual smooth Hodge Laplacian composed with Green is the complement of
its canonical harmonic projection. -/
theorem metricHodgeLaplacianTwoForm_smoothGreen
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o (smoothTwoFormCurvatureGreen g α) =
      α - smoothTwoFormCurvatureKernelProjection g α :=
  hodge_green_of_realizations g o α _ _
    (smoothTwoFormCurvatureGreen_toL2 g α)
    (smoothTwoFormCurvatureKernelProjection_toL2 g α)

/-- Green composed with the actual smooth Hodge Laplacian is the same harmonic
complement. -/
theorem smoothTwoFormCurvatureGreen_hodgeLaplacian
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    smoothTwoFormCurvatureGreen g (metricHodgeLaplacianTwoForm g o α) =
      α - smoothTwoFormCurvatureKernelProjection g α :=
  green_hodge_of_realizations g o α _ _
    (smoothTwoFormCurvatureGreen_toL2 g (metricHodgeLaplacianTwoForm g o α))
    (smoothTwoFormCurvatureKernelProjection_toL2 g α)

end IndexTheory
