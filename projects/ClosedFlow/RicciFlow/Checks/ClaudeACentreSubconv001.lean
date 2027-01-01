/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitCentreSubconvergeProof

/-! # Audit (Lane A): `CentredLimitCentreSubconvergeStatement` proved

Axioms of every theorem of `CentredLimitCentreSubconvergeProof.lean`, and a closure scan of
`centredLimitCentreSubconverge` for banned name fragments and for a cycle through the Claim
files (`CentredLimitCentre*`, other than the target itself and its own lemmas).
-/

set_option autoImplicit false
set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.centreScalarConstant_nonneg
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.centre_scalar_le
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.limitRow_centre_radius
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.limitRow_centre_potential
#print axioms RicciFlow.Bamler.Structure.CentredPastRows.limitRow_centre_floor
#print axioms RicciFlow.Bamler.Structure.centredLimitCentreSubconverge

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#csc_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "Cor_RRstar", "sorry", "hBoot", "Prop171Other", "NoncollapsedRFLimit",
    "prop161_frontier", "cor162_canonical_frontier", "CentredLimitCentreClaim",
    "CentredLimitCentreChart", "RadiusFloorStatement", "WindowCurvatureBound", "Enlarged",
    "CurvatureDecay"]
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    let unif := has s "Unif" && !(has s "Uniform") && !(has s "UnifEigen") && !(has s "UnifLoc")
    if bad.any (has s) || unif then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure size {seen.size}; name hits: {hits.toList}"

#csc_closure_scan RicciFlow.Bamler.Structure.centredLimitCentreSubconverge
