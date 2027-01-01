import RicciFlow.Bamler.Structure.Thm1528NullSliceAETwo

/-! Audit (Lane C): axioms and constant closure of the Theorem 15.28(b) almost-every-time
declarations (`Δ = 1, 2`) and their inputs, scanned for the banned and frontier name fragments
(15.80 declaration rule, plus `Thm1528Cover`, `NullAEOfCover`, `prop161`). -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.thm1528NullSliceAETwo
#print axioms RicciFlow.Bamler.Structure.thm1528NullSliceAEOne
#print axioms RicciFlow.Bamler.Structure.thm1528NullSliceAE_two_of_one
#print axioms RicciFlow.Bamler.Structure.thm1528NullSliceAE_piece

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#nsae_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink",
    "Thm1528Cover", "NullAEOfCover", "prop161", "bamStruct_thm_2_5", "Prop161", "Cor162",
    "CodimTwoRegularity", "canonicalSplittingRegularity_two", "canonicalSplittingRegularity_four",
    "SplitConeLimitStatementGen", "RStarEq", "Thm1528NullSliceEvery"]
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

#nsae_closure_scan RicciFlow.Bamler.Structure.thm1528NullSliceAETwo
#nsae_closure_scan RicciFlow.Bamler.Structure.thm1528NullSliceAEOne
#nsae_closure_scan RicciFlow.Bamler.Structure.thm1528NullSliceAE_two_of_one
#nsae_closure_scan RicciFlow.Bamler.Structure.thm1528NullSliceAE_piece
#nsae_closure_scan RicciFlow.Bamler.Structure.thm1528RadiusSelection
#nsae_closure_scan RicciFlow.Bamler.Structure.thm1528StarCoverPoleOne
#nsae_closure_scan RicciFlow.Bamler.Structure.truncRows_radius_zero
#nsae_closure_scan RicciFlow.Bamler.Structure.radius_zero_local_nullity_of_sublevel_covers
#nsae_closure_scan RicciFlow.Bamler.Structure.limitRowPoleParabolicMass
#nsae_closure_scan RicciFlow.Bamler.Structure.canonicalSplittingRegularity_one

/-! Hit triage. `LimitRowWindowRadiusTransferStatement._proof_1/_2` are auxiliary side-condition
proofs shared by the elaborator; the statement constant itself is not a hit. Their types, looked up
by name (so no identifier refers to an auxiliary declaration): -/
open Lean Elab Command in
/-- Print the type of the constant with the given dotted name. -/
elab "#nsae_type_of " s:str : command => do
  let n := s.getString.splitOn "." |>.foldl (fun acc c => Name.mkStr acc c) Name.anonymous
  match (← getEnv).find? n with
  | some ci => logInfo m!"{n} : {ci.type}"
  | none => logInfo m!"{n}: not found"

#nsae_type_of "RicciFlow.Bamler.Structure.LimitRowWindowRadiusTransferStatement._proof_1"
#nsae_type_of "RicciFlow.Bamler.Structure.LimitRowWindowRadiusTransferStatement._proof_2"
