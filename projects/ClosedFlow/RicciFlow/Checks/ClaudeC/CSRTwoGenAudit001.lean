import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityTwoGen

/-! Audit (Lane C): axioms and constant closure of the `CanonicalSplittingRegularity n 2`
compositions, scanned for the banned and frontier name fragments. -/

set_option linter.style.longLine false

#print axioms RicciFlow.Bamler.Structure.canonicalSplittingRegularityTwoGen_of_leaves
#print axioms RicciFlow.Bamler.Structure.canonicalSplittingRegularityTwoGen_of_openLeaves

open Lean Elab Command in
/-- Scan the constant closure of a declaration for banned fragments; print the hits. -/
elab "#csr2_closure_scan " id:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink",
    "prop161", "Cor172Chain"]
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

#csr2_closure_scan RicciFlow.Bamler.Structure.canonicalSplittingRegularityTwoGen_of_leaves
#csr2_closure_scan RicciFlow.Bamler.Structure.canonicalSplittingRegularityTwoGen_of_openLeaves

-- The `ℛ ⊆ ℛ*` input alone, for attribution of the hits above.
#csr2_closure_scan RicciFlow.Bamler.Structure.limitRowRegularStar

open Lean Elab Command in
/-- Hits in the closure of the first declaration that are not in the closure of the second. -/
elab "#csr2_closure_diff " a:ident b:ident : command => do
  let env ← getEnv
  let bad : List String := ["Box210NullEvery", "NashTransfer", "Cor172", "1580", "Gen'_of",
    "RadiusTransfer", "Thm214Nash", "StarCover", "SubseqSmooth", "Thm1528NullEvery",
    "LimitRegularFlat", "LimitRowAlongCapture", "Subconverge", "Cor_RRstar", "sorry",
    "hBoot", "ConeSliceLimit", "FlatLimitScalar", "Prop171Other", "TwoSplitConeLink",
    "prop161", "Cor172Chain", "Unif"]
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let close (root : Name) : NameSet := Id.run do
    let mut seen : NameSet := {}
    let mut stack : Array Name := #[root]
    while h : stack.size > 0 do
      let n := stack.back
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := env.find? n then
        for c in ci.getUsedConstantsAsSet do
          unless seen.contains c do stack := stack.push c
    return seen
  let sa := close a.getId
  let sb := close b.getId
  let hits := sa.toList.filter fun n => !(sb.contains n) && bad.any (has n.toString)
  logInfo m!"{a.getId} minus {b.getId}: name hits: {hits}"

#csr2_closure_diff RicciFlow.Bamler.Structure.canonicalSplittingRegularityTwoGen_of_openLeaves RicciFlow.Bamler.Structure.limitRowRegularStar
