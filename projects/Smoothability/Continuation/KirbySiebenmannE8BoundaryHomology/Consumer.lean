import Continuation.KirbySiebenmannE8BoundaryHomology.All

/-! Two core classes tested on one actual boundary-relative meridian disk. -/
noncomputable section
open Smoothability Smoothability.EightPlumbing DifferentialGeometry.Topology
local instance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

example :
    cocoreDiskPeriod (TopPair.singularCohomologyMap (cocorePair 7) 2 (relativeCoreClass 7)) = 1 ∧
    cocoreDiskPeriod (TopPair.singularCohomologyMap (cocorePair 7) 2 (relativeCoreClass 2)) = 0 ∧
    ∀ z : integralSingularHomology 4 Plumbing, z = 0 := by
  let := integralHomology_subsingleton_of_two_lt (k := 4) (by decide)
  exact ⟨cocorePair_own_period 7, (cocorePair_period 7 2).trans (ite_eq_right (by decide)),
    fun z => Subsingleton.elim z 0⟩
