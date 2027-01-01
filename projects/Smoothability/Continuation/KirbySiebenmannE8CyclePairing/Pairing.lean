import Continuation.KirbySiebenmannE8CyclePairing.Period

/-! The original integral cochain and cycle evaluation on the actual compact E₈ plumbing. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson
namespace Smoothability.EightPlumbing
open Kummer TauCeti

def integralCoreClass (i : Fin 8) : integralSingularCohomology 2 Plumbing :=
  (integralSingularCohomologyModuleEquiv Plumbing 2).symm (coreClass i)

theorem integralCoreClass_pullback (i j : Fin 8) :
    integralSingularCohomologyMap 2 (core j) (integralCoreClass i) =
      e8Plumbing.intersectionMatrix i j • positiveCoreCohomology := by
  apply (integralSingularCohomologyModuleEquiv ProjectiveLine 2).injective
  rw [integralSingularCohomologyModuleEquiv_naturality, integralCoreClass,
    LinearEquiv.apply_symm_apply, coreClass_pullback_eq_intersectionMatrix]
  change _ = (integralSingularCohomologyModuleEquiv ProjectiveLine 2)
    (e8Plumbing.intersectionMatrix i j •
      (integralSingularCohomologyModuleEquiv ProjectiveLine 2).symm
        projectiveLineCohomologyGenerator)
  rw [map_zsmul, LinearEquiv.apply_symm_apply]

/-- Evaluating the original i-th integral core Thom cochain class on the original positive
fundamental 2-cycle of the j-th sphere gives the exact integer entry, for all pairs. -/
theorem capEvaluation_integralCoreClass_coreCycle (i j : Fin 8) :
    capEvaluation 2 (integralCoreClass i) (coreCycle j) = e8Plumbing.intersectionMatrix i j := by
  rw [coreCycle, ← capEvaluation_natural, integralCoreClass_pullback]
  let F := (capEvaluationLinearMap (X := ProjectiveLine) 2).flip positiveCoreFundamental
  change F (e8Plumbing.intersectionMatrix i j • positiveCoreCohomology) = _
  rw [map_zsmul, show F positiveCoreCohomology = 1 from capEvaluation_positiveCoreFundamental,
    zsmul_eq_mul, mul_one]
  simp

end Smoothability.EightPlumbing
