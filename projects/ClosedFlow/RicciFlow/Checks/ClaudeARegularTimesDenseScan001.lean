/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RegularSliceNonCircular

/-! # Declaration-level closure scan for `RegularTimesDense′` and its consumers

Walks the transitive constant closure (types, definition values, theorem proofs, constructors)
of the listed roots and reports every project constant whose name contains a forbidden
fragment. -/

set_option autoImplicit false

open Lean Elab Command

namespace ClaudeARegularTimesDenseScan001

/-- Names whose declarations are expanded. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `BamStructBoxes => true
  | `_private => true
  | _ => false

/-- Constant closure through types, values, proofs and constructors. -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 3000000
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let n := stack.back!
    stack := stack.pop
    if !expandable n then continue
    let some ci := env.find? n | continue
    let mut deps := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => deps := deps ++ d.value.getUsedConstants
    | .thmInfo t => deps := deps ++ t.value.getUsedConstants
    | .opaqueInfo o => deps := deps ++ o.value.getUsedConstants
    | .inductInfo i => deps := deps ++ i.ctors.toArray
    | _ => pure ()
    for d in deps do
      if !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
  return seen

/-- Project constants of `s` whose name contains `p` (and not `ex`). -/
def hits (s : NameSet) (p : String) (ex : List String := []) : List Name :=
  s.toList.filter fun n =>
    let t := n.toString
    n.getRoot != `Lean && n.getRoot != `Mathlib && (t.splitOn p).length > 1 &&
      ex.all fun e => (t.splitOn e).length ≤ 1

/-- Fragments forbidden in the consumer closures. -/
def forbidden : List (String × List String) :=
  [("Box210NullEvery", []), ("NashTransfer", []), ("Prop173", []), ("Prop171", []),
   ("ConeChartsOfWorkingAssumptionThree", []), ("CodimTwoConeSliceLimitGen", []),
   ("CentredSplitStaticEntropyLimit", []), ("TwoSplitConeLinkCharts", []),
   ("Unif", ["Uniform", "uniform"]), ("hnash", []), ("NullEvery", []),
   ("SingularSliceNull", []), ("FixedTimeNull", []), ("Cor172", []),
   ("prop161_frontier", []), ("cor162_canonical_frontier", []), ("NoncollapsedRFLimit", [])]

/-- Fragments forbidden in the closure of the Δ = 1 star cover. -/
def forbiddenPole : List (String × List String) :=
  [("Prop161", []), ("Prop16", []), ("CodimTwoCone", []), ("ConeSlice", []),
   ("prop161", []), ("SplitCone", [])]

def report (root : Name) (fs : List (String × List String)) : CommandElabM Unit := do
  let env ← getEnv
  let s := closure env root
  let bad := fs.flatMap fun (p, ex) => hits s p ex
  logInfo m!"{root}: closure size {s.size}; hits ({bad.length}) {bad}"

#eval report ``RicciFlow.Bamler.Structure.thm1560RegularTimesDense forbidden
#eval report ``RicciFlow.Bamler.Structure.codimTwoRegularWorldlineComplete_of_leaves' forbidden
#eval report ``RicciFlow.Bamler.Structure.codimTwoRegularPointStaticChart_of_leaves' forbidden
#eval report ``RicciFlow.Bamler.Structure.thm1528StarCoverPoleOne forbiddenPole

end ClaudeARegularTimesDenseScan001
