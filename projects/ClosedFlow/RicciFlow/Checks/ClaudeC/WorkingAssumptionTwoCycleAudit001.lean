import RicciFlow.Bamler.Structure.WorkingAssumptionTwoProved

/-! Audit (Lane C): cycle check. The closure of Cor 16.2 (`workingAssumptionTwo`) must not
contain hLim, `hCone` (Lem_weak_bckwds_pseudo), `hDev` or Prop 17.3 constants. -/

open Lean Elab Command in
/-- List the closure constants whose names contain a cycle fragment. -/
elab "#cycle_scan " id:ident : command => do
  let env ← getEnv
  let has (s b : String) : Bool := (s.splitOn b).length > 1
  let frags : List String := ["CentredSplitStaticEntropyLimit", "centredSplitStaticEntropyLimit",
    "LemWeakBckwds", "lemWeakBckwds", "WeakBckwds", "weakBckwds", "FlatDevelopment",
    "flatDevelopment", "Prop173", "prop173", "Prop171", "prop171", "CentredBlowDown",
    "centredBlowDown"]
  let mut seen : NameSet := {}
  let mut stack : Array Name := #[id.getId]
  let mut hits : Array Name := #[]
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    if frags.any (has n.toString ·) then hits := hits.push n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet do
        unless seen.contains c do stack := stack.push c
  logInfo m!"{id.getId}: closure {seen.size}; cycle-fragment hits: {hits.toList}"

#print axioms RicciFlow.Bamler.Structure.workingAssumptionTwo
#cycle_scan RicciFlow.Bamler.Structure.workingAssumptionTwo
