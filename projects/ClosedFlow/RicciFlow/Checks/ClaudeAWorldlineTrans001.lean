/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren

/-! # Check: worldline transport for limit rows over one child

The child statement, the proved converse of Theorem 9.31(c), the assembly, their axioms, and
a scan of the assembly's constant closure for banned name fragments. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.LimitRowImageWorldlineCloseStatement
#check @RicciFlow.Bamler.Structure.limitRowConvergeImageClose
#check @RicciFlow.Bamler.Structure.limitRowWorldlineTransport_of_children

#print axioms RicciFlow.Bamler.Structure.limitRowConvergeImageClose
#print axioms RicciFlow.Bamler.Structure.limitRowWorldlineTransport_of_children

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#wlt_banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210NullEvery", "NashTransfer", "NullEvery", "Unif",
    "HCharts", "hCharts", "Prop173", "prop173", "Cor172", "cor172", "HOther", "hOther",
    "prop161_frontier", "cor162_canonical_frontier", "NoncollapsedRFLimit", "RRstar",
    "WindowNull", "CentredPastRadiusFloor", "WindowCurvatureBound", "Enlarged",
    "CurvatureDecay", "HBoot", "hBoot", "Gen1580", "Thm1580"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) &&
        !(has s "Uniform") then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; banned-fragment hits: {hits.toList}"

#wlt_banned_scan RicciFlow.Bamler.Structure.limitRowWorldlineTransport_of_children
#wlt_banned_scan RicciFlow.Bamler.Structure.LimitRowImageWorldlineCloseStatement
