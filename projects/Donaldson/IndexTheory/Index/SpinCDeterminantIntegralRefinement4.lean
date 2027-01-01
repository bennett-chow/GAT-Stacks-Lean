import IndexTheory.Index.SpinCDeterminantRefinement4
import IndexTheory.Index.SpinCDeterminantIntegralClass4
import IndexTheory.Index.OrbitLineGlobalThomNaturality
import Mathlib.Tactic.Linter

/-! Genuine cover-refinement invariance of the newly constructed determinant
integral class, using the actual equivariant unit-bundle map and proved
naturality of the constructed normalized Thom class. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.DeterminantIntegralRefinement4
open Bundle Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open DeterminantCircle4 DeterminantOrbitBase4 DeterminantIntegralClass4
open DeterminantRefinement4 CocycleRefinement4 OrbitPrincipalFiber
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ι κ : Type*} {C : SpinCCocycle4 I M ι} (R : CoverRefinement C κ)

theorem base_square (q : QuotientBase (X := (circleCore R.cocycle).TotalSpace)) :
    baseHomeomorph C (OrbitLinePullback.baseMap (unitMap R) (unitMap_equivariant R) q) =
      baseHomeomorph R.cocycle q := by
  induction q using Quotient.inductionOn with
  | h p => rfl

theorem inverse_base_square :
    (OrbitLineEulerPullback.baseMap (unitMap R) (unitMap_equivariant R) (continuous_unitMap R)).comp
      (inverseBase R.cocycle) = inverseBase C := by
  apply ContinuousMap.ext
  intro x
  apply (baseHomeomorph C).injective
  exact (base_square R ((baseHomeomorph R.cocycle).symm x)).trans
    (((baseHomeomorph R.cocycle).apply_symm_apply x).trans
      ((baseHomeomorph C).apply_symm_apply x).symm)

variable [CompactSpace M]

theorem firstChernClass_refinement :
    firstChernClass R.cocycle = firstChernClass C := by
  rw [firstChernClass_eq_original_euler R.cocycle,firstChernClass_eq_original_euler C]
  rw [OrbitLineGlobalThomNaturality.eulerClass_naturality
    (unitMap R) (unitMap_equivariant R) (continuous_unitMap R) (-1)]
  rw [← LinearMap.comp_apply,← integralSingularCohomologyMap_comp,inverse_base_square]

end IndexTheory.Index.Spin4.DeterminantIntegralRefinement4
#lint- only unusedArguments simpNF checkType synTaut
