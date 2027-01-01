import IndexTheory.Hodge.HodgeEnergy
import IndexTheory.Topology.DeRhamClass
import IndexTheory.DeRham.DeRhamStarShaped

/-! # The canonical class map on actual smooth harmonic forms

Uniqueness is proved from the actual adjoint identity, before any existence
argument. The degree-zero case uses the existing zeroth de Rham class map.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private def harmonicFormToClosed (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (metricHodgeLaplacian g k).ker →ₗ[ℝ]
      (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker :=
  (metricHodgeLaplacian g k).ker.subtype.codRestrict _ (fun α =>
    exteriorDerivative_eq_zero_of_metricHodgeLaplacian_eq_zero g k α α.property)

/-- The canonical map sends an actual harmonic k-form to its existing de Rham class. -/
def harmonicFormToDeRham (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (metricHodgeLaplacian g k).ker →ₗ[ℝ] deRhamCohomology (IM := I) (M := M) k :=
  (closedFormToDeRham k).comp (harmonicFormToClosed g k)

/-- The class-map law uses the existing canonical de Rham class map. -/
theorem harmonicFormToDeRham_apply (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : (metricHodgeLaplacian g k).ker) :
    harmonicFormToDeRham g k α = closedFormToDeRham (I := I) (M := M) k
      ⟨(α : DifferentialForm I M k),
        exteriorDerivative_eq_zero_of_metricHodgeLaplacian_eq_zero g k
          (α : DifferentialForm I M k) α.property⟩ := by
  change closedFormToDeRham k (harmonicFormToClosed g k α) = _
  apply congrArg (closedFormToDeRham k)
  apply Subtype.ext
  rfl

/-- Smooth harmonic representatives of a fixed de Rham class are unique in every degree. -/
theorem harmonicFormToDeRham_injective (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Injective (harmonicFormToDeRham g k) := by
  cases k with
  | zero =>
    intro α β h
    have he := DeRham.closedFormToDeRham_zero_injective h
    apply Subtype.ext
    exact congrArg (fun γ : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker =>
      (γ : DifferentialForm I M 0)) he
  | succ k =>
    intro α β h
    obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff k
      (harmonicFormToClosed g (k + 1) α) (harmonicFormToClosed g (k + 1) β)).mp h
    have ha := ((metricHodgeLaplacian_succ_eq_zero_iff g k α).mp α.property).2
    have hb := ((metricHodgeLaplacian_succ_eq_zero_iff g k β).mp β.property).2
    have hδ : metricCodifferential g k
        ((α : DifferentialForm I M (k + 1)) - (β : DifferentialForm I M (k + 1))) = 0 := by
      rw [map_sub, ha, hb, sub_self]
    have hi := metricFormL2Inner_exteriorDerivative g k γ
      ((α : DifferentialForm I M (k + 1)) - (β : DifferentialForm I M (k + 1)))
    change exteriorDerivative γ = (α : DifferentialForm I M (k + 1)) - β at hγ
    rw [hγ, hδ, metricFormL2Inner_zero_right] at hi
    exact Subtype.ext (sub_eq_zero.mp ((metricFormL2Inner_self_eq_zero g _).mp hi))

/-- In degree zero every existing de Rham class already has a harmonic representative. -/
theorem harmonicFormToDeRham_zero_surjective (g : SmoothRiemannianMetric I M) :
    Function.Surjective (harmonicFormToDeRham g 0) := by
  intro η
  obtain ⟨α, rfl⟩ := closedFormToDeRham_surjective 0 η
  refine ⟨⟨α, (metricHodgeLaplacian_zero_eq_zero_iff g α).mpr α.property⟩, ?_⟩
  rfl

end IndexTheory
