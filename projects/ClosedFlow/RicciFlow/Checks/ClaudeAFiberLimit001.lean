/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticFiberLimitProof

/-! # Axiom check: the E2″ fiber-limit child over the past limit and the forward extension

Pseudolocality (`closed_pseudolocality`) is applied on the rows in
`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry`; the two remaining children
are `CentredSplitStaticPastFiberLimitStatement` and `CentredForwardStaticExtensionStatement`.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.centred_window_subset
open RicciFlow.Bamler.Structure in
#print axioms ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticFiberLimit_of_children
#print axioms RicciFlow.Bamler.Structure.centredSplitStaticLimit_of_three_children

/-! Binder-cycle audit: the constant closure of each binder statement avoids the forbidden
level-three, Prop 17.x and frontier nodes. -/

open Lean Elab Command

namespace ClaudeAFiberLimit001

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
  ["hCharts", "ConeLinkCharts", "Prop173", "Prop17", "Cor172", "LimitRowWindowNashTransfer",
   "ConeChartsProduction", "Staged", "hOther", "prop161_frontier",
   "cor162_canonical_frontier", "Unif", "Thm1528", "Thm1550", "Thm1560", "Thm1569"]

/-- Project closure members (roots `RicciFlow`, `Bamler`) containing a fragment. -/
def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n =>
    (n.getRoot == `RicciFlow || n.getRoot == `Bamler) && (n.toString.splitOn p).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.CentredSplitStaticPastFiberLimitStatement,
      ``RicciFlow.Bamler.Structure.CentredForwardStaticExtensionStatement,
      ``RicciFlow.Bamler.Structure.CentredSplitStaticFiberLimitStatement,
      ``RicciFlow.Bamler.Structure.CentredBlowDownEntropyStatement,
      ``RicciFlow.Bamler.Structure.CentredSplitStaticLimitStatement,
      ``RicciFlow.Bamler.Structure.ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry,
      ``RicciFlow.Bamler.Structure.centredSplitStaticFiberLimit_of_children,
      ``RicciFlow.Bamler.Structure.centredSplitStaticLimit_of_three_children] do
    let s := closure env root
    let bad := forbidden.flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden hits {bad}"
    unless bad.isEmpty do throwError "forbidden name in closure of {root}: {bad}"

end ClaudeAFiberLimit001
