import IndexTheory.Topology.DeRhamClass
import IndexTheory.Integration.FormalAdjointTwoForm

/-! # The canonical cohomology map on harmonic two-forms -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private def harmonicTwoFormToClosed
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (metricHodgeLaplacianTwoForm g o).ker →ₗ[ℝ]
      (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker :=
  (metricHodgeLaplacianTwoForm g o).ker.subtype.codRestrict _ (fun α =>
    ((metricHodgeLaplacianTwoForm_eq_zero_iff g o α).mp α.property).1)

/-- The canonical map sends an actual smooth harmonic two-form to its existing
de Rham cohomology class. -/
def harmonicTwoFormToDeRham
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    (metricHodgeLaplacianTwoForm g o).ker →ₗ[ℝ]
      deRhamCohomology (IM := I) (M := M) 2 :=
  (closedFormToDeRham 2).comp (harmonicTwoFormToClosed g o)

/-- Harmonic representatives of the same de Rham class are equal. This proves
uniqueness without assuming the existence of any harmonic representative. -/
theorem harmonicTwoFormToDeRham_injective
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    Function.Injective (harmonicTwoFormToDeRham g o) := by
  intro α β h
  obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff 1
    (harmonicTwoFormToClosed g o α) (harmonicTwoFormToClosed g o β)).mp h
  have ha := ((metricHodgeLaplacianTwoForm_eq_zero_iff g o α).mp α.property).2
  have hb := ((metricHodgeLaplacianTwoForm_eq_zero_iff g o β).mp β.property).2
  have hδ : metricCodifferentialTwoForm g o
      ((α : DifferentialForm I M 2) - (β : DifferentialForm I M 2)) = 0 := by
    rw [map_sub, ha, hb, sub_self]
  have hi := metricCodifferentialTwoForm_formalAdjoint g o γ
    ((α : DifferentialForm I M 2) - (β : DifferentialForm I M 2))
  change exteriorDerivative γ = (α : DifferentialForm I M 2) - (β : DifferentialForm I M 2) at hγ
  rw [hγ, hδ, metricFormL2Inner_zero_right] at hi
  exact Subtype.ext (sub_eq_zero.mp
    ((metricFormL2Inner_self_eq_zero g ((α : DifferentialForm I M 2) - (β : DifferentialForm I M 2))).mp hi))

end IndexTheory
