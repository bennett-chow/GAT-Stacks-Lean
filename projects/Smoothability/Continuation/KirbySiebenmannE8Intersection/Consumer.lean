import Continuation.KirbySiebenmannE8Intersection.All

/-! Three actual geometric branches of the integral core-class calculation. -/
noncomputable section
open Smoothability Smoothability.Kummer Smoothability.EightPlumbing TauCeti CategoryTheory
local instance consumerLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ

example :
    singularModuleCohomologyMap ℤ 2 (core 2) (coreClass 2) =
      (-2 : ℤ) • projectiveLineCohomologyGenerator ∧
    singularModuleCohomologyMap ℤ 2 (core 7) (coreClass 2) =
      (pointPair 2).singularCohomologyπ Rℤ ℤ Rℤ 2 ((pointCoordinate 2).symm 1) ∧
    singularModuleCohomologyMap ℤ 2 (core 7) (coreClass 3) = 0 ∧
    e8Plumbing.intersectionMatrix.det = 1 := by
  refine ⟨coreClass_pullback_self 2, coreClass_pullback_adjacent ?_,
    coreClass_pullback_nonedge (by decide) ?_, intersectionMatrix_det⟩
  · exact (e8Plumbing_adj _ _).mpr (by decide)
  · rw [e8Plumbing_adj]
    decide
