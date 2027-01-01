/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528HeatFlowSplit

/-! # Axiom check J776: Theorem 15.28(d), split into leaves

1. `#print axioms` of the public theorems of `Thm1528HeatFlowSplit.lean`.
2. Constant-closure scan (`#j776_scan`, the `#j759_scan` pattern) of the glue theorems for the
   guarded name fragments of the J776 brief.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.thm1528_chartValue_sub
#print axioms RicciFlow.Bamler.Structure.thm1528RegularHeatSolution_sub
#print axioms RicciFlow.Bamler.Structure.thm1528KernelHeatFlow_bounded
#print axioms RicciFlow.Bamler.Structure.thm1528KernelHeatFlowRegular_of_children
#print axioms RicciFlow.Bamler.Structure.thm1528HeatZeroUniqueness_of_children
#print axioms RicciFlow.Bamler.Structure.thm1528HeatUniquenessOfNull_of_zero
#print axioms RicciFlow.Bamler.Structure.thm1528HeatFlow_of_children
#print axioms RicciFlow.Bamler.Structure.thm1528HeatFlow_of_leaves

open Lean Elab Command in
/-- Constant-closure scan for guarded name fragments, with the kind of each hit. -/
elab "#j776_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["NashRowOriginalRadius", "nashRowOriginalRadius",
    "Box216BridgeTransport", "box216BridgeTransport", "Thm1569TensorStatement",
    "pointedNashBasicProperties_on_interval", "Thm1569PoleNashConvergenceStatement",
    "Thm1569PoleTopSingularNullStatement", "CurvBall", "WeakBckwdsPseudo", "NashTransferCore",
    "hessTensorAt", "DevWA", "sorryAx"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if frags.any (has s ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  let kinds := hits.map fun hn => match env.find? hn with
    | some (.thmInfo _) => s!"{hn} [theorem]"
    | some (.defnInfo _) => s!"{hn} [def]"
    | some (.axiomInfo _) => s!"{hn} [AXIOM]"
    | some _ => s!"{hn} [other]"
    | none => s!"{hn} [missing]"
  logInfo m!"{id.getId}: closure {seen.size}; fragment hits ({hits.size}): {kinds.toList}"

#j776_scan RicciFlow.Bamler.Structure.thm1528HeatFlow_of_children
#j776_scan RicciFlow.Bamler.Structure.thm1528HeatFlow_of_leaves
