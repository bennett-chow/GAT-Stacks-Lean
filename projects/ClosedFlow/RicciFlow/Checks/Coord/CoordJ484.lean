/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeALEB1iiiDischarge

/-! # Axiom check J484: B1-iii closure scan; ConeALE #7′ with `hiii` discharged

1. `#print axioms` of B1-iii `nashRowLimitCurvatureRadiusFloor'_proved` (J476) and of the two
   add-only siblings of `ConeALEB1iiiDischarge.lean`.
2. Constant-closure scan (`#j484_scan`, the `#j459_scan` pattern of `AuditJ459.lean`) of B1-iii
   for forbidden name fragments, with the kind of each hit and up to four direct users of it, and
   the list of every `…Statement…` constant in the closure.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_proved
#print axioms RicciFlow.Bamler.Structure.nashRowStarCover'_euclidean_of_spine
#print axioms RicciFlow.Bamler.Structure.bamStruct_thm_2_16'_coneALE_B1iii

open Lean Elab Command in
/-- Constant-closure scan: forbidden fragments (kind and direct users of each hit), and all
`Statement` constants. -/
elab "#j484_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["NashRowStarCover", "nashRowStarCover", "NashRowOriginalRadius",
    "nashRowOriginalRadius", "Lem_tdrrm", "LemTdrrm", "lemTdrrm", "Tdrrm", "tdrrm",
    "Box216BridgeTransport", "box216BridgeTransport", "BridgeTransport", "hessTensorAt",
    "Thm1569TensorStatement", "Thm1569Tensor", "thm1569Tensor", "WeakBckwdsDev",
    "weakBckwdsDev", "WideSlab", "wideSlab", "StaticCone", "staticCone", "FarKernel",
    "NashTransferCore", "nashTransferCore", "Box216", "box216", "Box218", "box218",
    "bamStruct", "BamStructBoxes", "Checks", "sorryAx"]
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  let mut stmts : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    order := order.push n
    let s := n.toString
    if frags.any (has s ·) then hits := hits.push n
    if (has s "RicciFlow" || has s "Bamler") && has s "Statement" then stmts := stmts.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; fragment hits ({hits.size}): {hits.toList}"
  for hn in hits do
    let kind : String := match env.find? hn with
      | some (.thmInfo _) => "theorem"
      | some (.defnInfo _) => "def"
      | some (.axiomInfo _) => "AXIOM"
      | some (.opaqueInfo _) => "opaque"
      | some _ => "other"
      | none => "missing"
    let mut users : Array Name := #[]
    for c in order do
      if users.size < 4 then
        if let some ci := env.find? c then
          if ci.getUsedConstantsAsSet.contains hn then users := users.push c
    logInfo m!"hit {hn} [{kind}] used by {users.toList}"
  logInfo m!"{id.getId}: Statement constants ({stmts.size}): {stmts.toList}"

#j484_scan RicciFlow.Bamler.Structure.nashRowLimitCurvatureRadiusFloor'_proved
