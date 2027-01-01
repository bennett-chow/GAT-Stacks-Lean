/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560KernelIdentityTranslationRoute

/-! # Axiom audit and closure scan (Claude A): the kernel identity over the row translation child

`Thm1560KernelIdentityTranslationRoute.lean`: local charts from glued maps, the weak left kernel
identity and `eq_K_dt_invariant` over `Thm1560RowTranslationAsymptoticStatement`, and the
forward-reach consumer siblings. The scan walks the transitive constant closure (types, values,
proofs, constructors) of each root and reports project constants whose names contain a
forbidden fragment (the lane's forbidden list, and the level-2 / downstream names for the route
declarations). -/

set_option autoImplicit false

open Lean Elab Command

namespace ClaudeAKerTransRoute001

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

/-- Level-2 premises and names downstream of Prop 16.1 / `hConeLimG`. -/
def level2 : List (String × List String) :=
  [("WorkingAssumption", []), ("CSR", []), ("Thm1528", []), ("thm1528", []),
   ("Thm1550", ["Thm1550Reg", "thm1550Reg"]), ("Thm1560Static", []), ("thm1560Static", []),
   ("Thm1569", []), ("thm1569", []), ("Prop161", []), ("prop161", []), ("Prop16", []),
   ("CodimTwoCone", []), ("ConeSlice", []), ("hConeLim", [])]

#print axioms RicciFlow.Bamler.Structure.ktrDensityLimit_eq
#print axioms RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsAlong'.toLocalChartsAlong
#print axioms RicciFlow.Bamler.Structure.limitRowLocalChartsAlong_of_glueAlong
#print axioms RicciFlow.Bamler.Structure.limitRowLocalChartsAlong_glue
#print axioms RicciFlow.Bamler.Structure.thm1560KernelWeakLeft_of_rowAsymptotic
#print axioms RicciFlow.Bamler.Structure.thm1560KernelIdentity_of_rowAsymptotic
#print axioms RicciFlow.Bamler.Structure.codimTwoWorldline_forward_of_forwardReach'
#print axioms RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach'
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAge_of_forwardReach'
#print axioms RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_forwardReachLarge'

#eval report ``RicciFlow.Bamler.Structure.ktrDensityLimit_eq forbidden
#eval report ``RicciFlow.Bamler.Structure.ktrDensityLimit_eq level2
#eval report ``RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsAlong'.toLocalChartsAlong forbidden
#eval report ``RicciFlow.Bamler.Structure.LimitRowSpacetimeMapsAlong'.toLocalChartsAlong level2
#eval report ``RicciFlow.Bamler.Structure.limitRowLocalChartsAlong_of_glueAlong forbidden
#eval report ``RicciFlow.Bamler.Structure.limitRowLocalChartsAlong_of_glueAlong level2
#eval report ``RicciFlow.Bamler.Structure.limitRowLocalChartsAlong_glue forbidden
#eval report ``RicciFlow.Bamler.Structure.limitRowLocalChartsAlong_glue level2
#eval report ``RicciFlow.Bamler.Structure.thm1560KernelWeakLeft_of_rowAsymptotic forbidden
#eval report ``RicciFlow.Bamler.Structure.thm1560KernelWeakLeft_of_rowAsymptotic level2
#eval report ``RicciFlow.Bamler.Structure.thm1560KernelIdentity_of_rowAsymptotic forbidden
#eval report ``RicciFlow.Bamler.Structure.thm1560KernelIdentity_of_rowAsymptotic level2
#eval report ``RicciFlow.Bamler.Structure.codimTwoWorldline_forward_of_forwardReach' forbidden
#eval report
  ``RicciFlow.Bamler.Structure.codimTwoBadRowRegularSliceNonemptyStatic_of_forwardReach' forbidden
#eval report
  ``RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAge_of_forwardReach' forbidden
#eval report ``RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_forwardReachLarge' forbidden

/-! Baselines: the proved pieces and the original consumers (hits there are pre-existing). -/

#eval report ``RicciFlow.Bamler.Structure.limitRowGlueMapsCoreTendsto' forbidden
#eval report ``RicciFlow.Bamler.Structure.limitRowGlueMapsCoreTendsto' level2
#eval report ``RicciFlow.Bamler.Structure.limitRowRegularStar forbidden
#eval report ``RicciFlow.Bamler.Structure.limitRowRegularStar level2
#eval report ``RicciFlow.Bamler.Structure.thm1560KernelIdentity_of_glueCore forbidden
#eval report ``RicciFlow.Bamler.Structure.codimTwoWorldline_forward_of_forwardReach forbidden
#eval report
  ``RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAge_of_forwardReach forbidden
#eval report ``RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_forwardReachLarge forbidden

end ClaudeAKerTransRoute001
