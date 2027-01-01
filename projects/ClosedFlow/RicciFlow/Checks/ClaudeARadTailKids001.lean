/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRadiusTailChildrenProof

/-! # Axiom check: the level-two radius-tail children over their row sub-children -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.radialTestGenerator_bounds
#print axioms RicciFlow.Bamler.Structure.rowSliceSmallRadialTailLevelTwo_of_test
#print axioms RicciFlow.Bamler.Structure.rowSliceRadiusClaimTailLevelTwo_of_children
#print axioms RicciFlow.Bamler.Structure.rowSliceRadiusTailLevelTwo_of_rowChildren

/-! Binder-cycle audit: the constant closure of each binder statement avoids the forbidden
level-three and Prop 17.x nodes. -/

open Lean Elab Command

namespace ClaudeARadTailKids001

/-- Names whose definitions are expanded in the closure. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `_private => true
  | _ => false

/-- The constant closure of `root`, through types, values and constructors. -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 400000
  while stack.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let n := stack.back!
    stack := stack.pop
    if !expandable n then continue
    let some ci := env.find? n | continue
    let mut deps := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => deps := deps ++ d.value.getUsedConstants
    | .opaqueInfo o => deps := deps ++ o.value.getUsedConstants
    | .inductInfo i => deps := deps ++ i.ctors.toArray
    | _ => pure ()
    for d in deps do
      if !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
  return seen

/-- Forbidden name fragments. -/
def forbidden : List String :=
  ["TwoSplitConeLinkCharts", "Prop173", "Prop17", "Cor172", "LimitRowWindowNashTransfer",
   "ConeChartsProduction", "Staged", "prop161_frontier", "cor162_canonical_frontier",
   "Unif", "RowMaximalStaticSlice", "SplitConeLimit",
   "IsRowMaximal", "Thm1528", "Thm1550", "Thm1560", "Thm1569"]

/-- Auxiliary proof lemmas (`…._proof_n`), shared by the elaborator between declarations
whose proof terms coincide; their types are listed separately below. -/
def isAuxProof (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_"
  | _ => false

/-- Project closure members (roots `RicciFlow`, `Bamler`) containing a fragment, other than
auxiliary proof lemmas. -/
def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n =>
    (n.getRoot == `RicciFlow || n.getRoot == `Bamler) && !isAuxProof n &&
      (n.toString.splitOn p).length > 1

/-- Auxiliary proof lemmas in the closure containing a fragment. -/
def auxHits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n => isAuxProof n && (n.toString.splitOn p).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.RowSliceRadialTestLevelTwoStatement,
      ``RicciFlow.Bamler.Structure.RowSliceClaimGoodSetLevelTwoStatement,
      ``RicciFlow.Bamler.Structure.RowSliceClaimRadialMassLevelTwoStatement,
      ``RicciFlow.Bamler.Structure.rowSliceSmallRadialTailLevelTwo_of_test,
      ``RicciFlow.Bamler.Structure.rowSliceRadiusClaimTailLevelTwo_of_children] do
    let s := closure env root
    let bad := forbidden.flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden hits {bad}"
    for a in forbidden.flatMap (auxHits s) do
      let some ci := env.find? a | continue
      logInfo m!"{root}: auxiliary proof {a} : {ci.type}"
    unless bad.isEmpty do throwError "forbidden name in closure of {root}: {bad}"

end ClaudeARadTailKids001
