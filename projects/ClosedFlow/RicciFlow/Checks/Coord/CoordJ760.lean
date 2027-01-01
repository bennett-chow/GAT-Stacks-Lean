/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowChartScalingProof

/-! # Axiom check J760: Theorem 15.69 one-chart scaling child over the flow-map children

1. `#print axioms` of the public theorems of `Thm1569FlowChartScalingProof.lean`.
2. Constant-closure scan (`#j760_scan`) of the closers for the guarded name fragments of the J760
   brief. Hits inside the frozen statement Props (e.g. `hessTensorAt` in `Thm1569SolitonEq`) are
   expected.
-/

set_option autoImplicit false

#print axioms RicciFlow.Geometry.riemannianEDistOf_map_le_mul_of_inner_le
#print axioms RicciFlow.Bamler.Structure.thm1569_exists_sliceManifold_val
#print axioms RicciFlow.Bamler.Structure.thm1569FlowChartScaling_of_flowMap
#print axioms RicciFlow.Bamler.Structure.thm1569DilationIsometry_of_flowMap

open Lean Elab Command in
/-- Constant-closure scan for guarded name fragments, with the kind of each hit. -/
elab "#j760_scan " id:ident : command => do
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

#j760_scan RicciFlow.Bamler.Structure.thm1569FlowChartScaling_of_flowMap
#j760_scan RicciFlow.Bamler.Structure.thm1569DilationIsometry_of_flowMap
-- provenance of the hits: the frozen statement Props and the pre-existing proved lemmas used
#j760_scan RicciFlow.Bamler.Structure.Thm1569FlowChartScalingStatement
#j760_scan RicciFlow.Bamler.Structure.Thm1569FlowMapSmoothStatement
#j760_scan RicciFlow.Bamler.Structure.thm1569_regularChart_dim_eq
#j760_scan RicciFlow.Bamler.Structure.thm1569FlowLineUnique
#j760_scan RicciFlow.Geometry.riemannianEDistOf_map_le_mul_of_inner_le
