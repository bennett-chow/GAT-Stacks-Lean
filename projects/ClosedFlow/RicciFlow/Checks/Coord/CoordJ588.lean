/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569PoleNashConvergenceAssembled

/-! # Axiom check J588: Theorem 15.69 pole Nash convergence assembled over CSR`(n, 3)`

1. `#print axioms` of every public theorem of `Thm1569PoleNashConvergenceAssembled.lean`.
2. Constant-closure scan (`#j588_scan`, the `#j484_scan` pattern) of
   `thm1569PoleNashConvergence_of_csrThree` and `thm1569Scalar_euclidean_of_spineLeaves` for the
   guarded name fragments (hstar route, original-radius rows, `Lem_tdrrm`, bridge transport,
   tensor statement, `pointedNashBasicProperties_on_interval`), and the direct users of each
   proved hit within the closure (`#j588_users`).
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.thm1569PoleTopRadiusTransfer
#print axioms RicciFlow.Bamler.Structure.thm1569PoleTopRegularStar
#print axioms RicciFlow.Bamler.Structure.thm1569PoleNashConvergence_of_poleSingularNull
#print axioms RicciFlow.Bamler.Structure.thm1569PoleNashConvergence_of_csrThree
#print axioms RicciFlow.Bamler.Structure.thm1569PoleNashConvergence_of_spineLeaves
#print axioms RicciFlow.Bamler.Structure.thm1569Scalar_of_csrThree_rowW_limitPassage
#print axioms RicciFlow.Bamler.Structure.thm1569Scalar_euclidean_of_spineLeaves

open Lean Elab Command in
/-- Constant-closure scan for guarded name fragments, with the kind of each hit. -/
elab "#j588_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["rowStarCover_sweep", "NashRowStarCover", "nashRowStarCover",
    "NashRowOriginalRadius", "nashRowOriginalRadius", "Tdrrm", "tdrrm", "Lem_tdrrm",
    "Box216BridgeTransport", "box216BridgeTransport", "Thm1569TensorStatement",
    "pointedNashBasicProperties_on_interval", "Sweep", "sorryAx"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  let mut stmts : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let s := n.toString
    if frags.any (has s ·) then hits := hits.push n
    if has s "RicciFlow.Bamler.Structure" && has s "Statement" then stmts := stmts.push n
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
  logInfo m!"{id.getId}: Structure Statement constants ({stmts.size}): {stmts.toList}"

open Lean Elab Command in
/-- Direct users, within the constant closure of a root, of the constants whose name contains a
fragment (at most six users listed). -/
elab "#j588_users " id:ident frag:str : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let f := frag.getString
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut users : Array String := #[]
  let mut count : Nat := 0
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      let used := ci.getUsedConstantsAsSet
      if used.toList.any (fun c => has c.toString f) && !has n.toString f then
        count := count + 1
        if users.size < 6 then users := users.push n.toString
      for c in used do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: direct users of `{f}` ({count}): {users.toList}"

#j588_scan RicciFlow.Bamler.Structure.thm1569PoleNashConvergence_of_csrThree
#j588_users RicciFlow.Bamler.Structure.thm1569PoleNashConvergence_of_csrThree
  "pointedNashBasicProperties_on_interval"
#j588_users RicciFlow.Bamler.Structure.thm1569PoleNashConvergence_of_csrThree
  "local_time_comparison'"
#j588_users RicciFlow.Bamler.Structure.thm1569PoleNashConvergence_of_csrThree
  "chart_spatial_proximity'"
#j588_users RicciFlow.Bamler.Structure.thm1569PoleNashConvergence_of_csrThree "nashTransferCore'"
#j588_scan RicciFlow.Bamler.Structure.thm1569Scalar_euclidean_of_spineLeaves
#j588_users RicciFlow.Bamler.Structure.thm1569Scalar_euclidean_of_spineLeaves
  "pointedNashBasicProperties_on_interval"
#j588_users RicciFlow.Bamler.Structure.thm1569Scalar_euclidean_of_spineLeaves
  "noncollapsedRFLimitTdrrm"
