import IndexTheory.SpinCIndex.Applications.RelativeSmoothIntegration

/-! Exact comparison in the existing relative smooth cohomology, retaining the crucial vanishing of the actual primitive on the specified subspace. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeIntegrationExactComparison
open IndexTheory.DeRham RelativeSmoothIntegration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- Exactness identifies the ACTUAL relative integration classes when the primitive vanishes on A. -/
theorem integrationClass_eq_of_sub_eq_exterior (A : Set M) (k : ℕ)
    (α β : DifferentialForm I M (k + 1))
    (hαA : ∀ x ∈ A, α x = 0) (hβA : ∀ x ∈ A, β x = 0)
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (hβ : DifferentialForm.exteriorDerivative β = 0)
    (γ : DifferentialForm I M k) (hγ : ∀ x ∈ A, γ x = 0)
    (hd : α - β = DifferentialForm.exteriorDerivative γ) :
    integrationClass A (k + 1) α hαA hα = integrationClass A (k + 1) β hβA hβ := by
  apply sub_eq_zero.mp
  unfold integrationClass
  rw [← map_sub]
  apply (relCocycleClass_eq_zero_iff_succ A k _).mpr
  refine ⟨integrationCochain A k γ hγ, ?_⟩
  apply Subtype.ext
  change smoothCoboundary k (deRhamCochainMap k γ) =
    deRhamCochainMap (k + 1) α - deRhamCochainMap (k + 1) β
  rw [← deRhamCochainMap_exteriorDerivative, ← map_sub, hd]

end IndexTheory.SpinCIndex.RelativeIntegrationExactComparison
