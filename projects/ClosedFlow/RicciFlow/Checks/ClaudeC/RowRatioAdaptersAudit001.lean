import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRatioAdapters

/-! Axiom audit (Lane C): the row children at `-a` read from the RowRadiusRatio′ children. -/

set_option linter.style.longLine false

open RicciFlow.Bamler.Structure

#print axioms codimTwoTdrrmRowEntropyFloor_ofRatio
#print axioms codimTwoTdrrmRowStatic_ofRatio
#print axioms codimTwoTdrrmRowTransport_ofRatio
#print axioms codimTwoTdrrmRowRadialMass_ofRatio
#print axioms codimTwoTdrrmRowSplit_of_large
#print axioms regularPartCompactCapture
#print axioms codimTwoRegularSliceConeDataAtAge_of_tailLargeNotFull

/-! Constant-closure scan for the banned names (substring match on every constant reached from
the type and value of each headline theorem). -/

open Lean Elab Command in
/-- Print the constants in the closure of `id` whose names contain a banned substring. -/
elab "#scan_banned " id:ident ex:ident* : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverload id
  let exs ← ex.mapM fun e => liftCoreM <| realizeGlobalConstNoOverload e
  let pats := ["Box210NullEvery", "bamStruct_thm_2_5", "RadiusTransfer", "NashTransfer",
    "Cor_RRstar_RR", "RRstar", "StarCover", "SubseqSmoothSubset", "Thm214Nash", "AllPhi",
    "allPhi", "AllDelta", "allDelta", "Thm1528NullEvery", "Unif", "CodimTwoLimitRegularFlatGen",
    "of_limitRegularFlat", "regularPartCompactCapture_open"]
  let mut seen : NameSet := {}
  -- constants reached from the excluded (allowed) roots are skipped
  let mut todo : Array Name := exs
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
  let excluded := seen.size
  todo := #[root]
  let mut hits : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let s := c.toString
    let s' := s.replace "Uniform" ""
    if pats.any (fun p => (s'.splitOn p).length > 1) then
      hits := hits.push c
    if let some ci := env.find? c then
      for d in ci.getUsedConstantsAsSet do
        unless seen.contains d do todo := todo.push d
  logInfo m!"{root} minus {exs}: closure size {seen.size - excluded}; banned-substring hits: {hits}"

#scan_banned codimTwoTdrrmRowEntropyFloor_ofRatio
#scan_banned codimTwoTdrrmRowStatic_ofRatio
#scan_banned codimTwoTdrrmRowTransport_ofRatio
#scan_banned codimTwoTdrrmRowRadialMass_ofRatio
#scan_banned codimTwoTdrrmRowSplit_of_large
#scan_banned regularPartCompactCapture
#scan_banned codimTwoRegularSliceConeDataAtAge_of_tailLargeNotFull
#scan_banned regularPartCompactCapture limitRowRegularStar
#scan_banned codimTwoRegularSliceConeDataAtAge_of_tailLargeNotFull limitRowRegularStar
#scan_banned limitRowRegularStar
