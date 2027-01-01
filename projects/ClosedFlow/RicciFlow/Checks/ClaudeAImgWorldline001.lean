/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineCloseProof

/-! Axiom audit (Claude A): closeness to the image worldline over children (a) and (c), with the
proved static distortion (b). -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.staticDistortion_step
#print axioms RicciFlow.Bamler.Structure.staticDistortion_of_floor_steps
#print axioms RicciFlow.Bamler.Structure.staticDistortion_of_curvatureRadius_floor
#print axioms RicciFlow.Bamler.Structure.limitRowImageWorldlineClose_of_children
#print axioms RicciFlow.Bamler.Structure.limitRowImageWorldlineFloor_of_static

open Lean Elab Command in
/-- Transitive constant closure of a declaration. -/
private def iwcClosure (env : Environment) (n : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut acc : Array Name := #[]
  let mut todo : Array Name := #[n]
  for _ in [0:10000000] do
    match todo.back? with
    | none => break
    | some c =>
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      acc := acc.push c
      if let some ci := env.find? c then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then todo := todo.push d
  return acc

open Lean Elab Command in
/-- Count closure constants whose names contain the forbidden patterns. -/
elab "#iwc_scan " id:ident : command => do
  let env ← getEnv
  let s := iwcClosure env id.getId
  let has (n : Name) (p : String) : Bool := (n.toString.splitOn p).length > 1
  let pats := ["NashTransfer", "NoncollapsedRFLimit", "Unif", "hCharts", "Prop173",
    "Box210NullEvery", "prop161_frontier", "cor162_canonical_frontier", "CentredPastRadiusFloor",
    "WindowCurvatureBound", "CurvatureDecay"]
  let mut out := m!"{id.getId}: closure size {s.size}"
  for p in pats do
    let c := (s.filter fun n => has n p && !has n "Uniform" && !has n "uniform").size
    out := out ++ m!"; {p}: {c}"
  let u := s.filter fun n => has n "Unif" && !has n "Uniform" && !has n "uniform"
  logInfo (out ++ m!"\nUnif matches: {u.toList.take 60}")

#iwc_scan RicciFlow.Bamler.Structure.staticDistortion_of_curvatureRadius_floor
#iwc_scan RicciFlow.Bamler.Structure.limitRowImageWorldlineClose_of_children
#iwc_scan RicciFlow.Bamler.Structure.limitRowImageWorldlineFloor_of_static
