import IndexTheory.SpinCIndex.Applications.RelativeSmoothIntegration
import IndexTheory.DeRham.LocalRelativeHomologyComparison

/-! The existing relative Kronecker pairing evaluates the integration class on the same original smooth relative cycle and coefficient-one simplex. -/

noncomputable section
open Set DifferentialGeometry CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeIntegrationEvaluation
open IndexTheory.DeRham RelativeSmoothIntegration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- The existing relative Kronecker pairing is literal integration on the same represented chain. -/
theorem integrationClass_pairing (A : Set M) (k : ℕ)
    (α : DifferentialForm I M k) (hA : ∀ x ∈ A, α x = 0)
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (z : locRelCycles I A k) :
    relKroneckerPairing I M A k (integrationClass A k α hA hα)
      (locRelHomologyEquiv I A k (locRelClass I A k z)) =
      kroneckerChain I M k (deRhamCochainMap k α) z.val := by
  rw [locRelHomologyEquiv_locRelClass]
  change relKroneckerPairing I M A k (relCocycleClass A k _)
    (relCycleClass A k (locRelCyclesToRelCycles A k z)) = _
  rw [relKroneckerPairing_apply]
  exact relKroneckerChain_mk A k (integrationCochain A k α hA) z.val

/-- Evaluation on a coefficient-one simplex is its genuine simplex integral. -/
theorem integrationClass_pairing_simplex (A : Set M) (k : ℕ)
    (α : DifferentialForm I M k) (hA : ∀ x ∈ A, α x = 0)
    (hα : DifferentialForm.exteriorDerivative α = 0)
    (σ : SmoothSimplex I M k) (hσ : Finsupp.single σ 1 ∈ locRelCycles I A k) :
    relKroneckerPairing I M A k (integrationClass A k α hA hα)
      (locRelHomologyEquiv I A k (locRelClass I A k ⟨Finsupp.single σ 1,hσ⟩)) =
      integralSimplex α σ := by
  rw [integrationClass_pairing, kroneckerChain_single, one_mul]
  rfl

end IndexTheory.SpinCIndex.RelativeIntegrationEvaluation
