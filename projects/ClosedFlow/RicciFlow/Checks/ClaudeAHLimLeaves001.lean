/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticEntropyLimitCurrentLeaves

/-! Audit (Claude A): `hLim` at `n = 4` over the currently open leaves, with a banned-fragment
scan of its constant closure. -/

set_option autoImplicit false

open Lean Elab Command in
/-- List the project constants of the closure whose names contain a banned fragment. -/
elab "#hlim_banned_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["Box210", "box210", "NashTransfer", "nashTransfer",
    "NoncollapsedRFLimit", "noncollapsedRFLimit", "NullEvery", "Unif", "unif", "Cor172",
    "cor172", "Prop173", "prop173", "TwoSplitConeLinkCharts", "twoSplitConeLinkCharts",
    "frontier", "Frontier", "RRstar", "Boot", "boot", "hOther"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if (has s "RicciFlow" || has s "Bamler") && frags.any (has s ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; banned-fragment hits ({hits.size}): {hits.toList}"

open RicciFlow.Bamler.Structure

#check @centredSplitStaticEntropyLimit_of_currentLeaves
#check @centredSplitStaticEntropyLimit_four_of_currentLeaves
#print axioms centredSplitStaticEntropyLimit_of_currentLeaves
#print axioms centredSplitStaticEntropyLimit_four_of_currentLeaves
#hlim_banned_scan RicciFlow.Bamler.Structure.centredSplitStaticEntropyLimit_four_of_currentLeaves
