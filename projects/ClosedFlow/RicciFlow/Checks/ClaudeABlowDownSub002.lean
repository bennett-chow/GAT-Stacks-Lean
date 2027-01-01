/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBlowDownSubseqEntropyProof

/-! # Axiom check: the blow-down subsequence child over `Lem_weak_bckwds_pseudo` -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.exists_small_drop_of_bounded
#print axioms RicciFlow.Bamler.Structure.exists_diagonal_index
#print axioms RicciFlow.Bamler.Structure.exists_blowDown_scales
#print axioms RicciFlow.Bamler.Structure.centredBlowDownSubseqEntropy_of_children
#print axioms RicciFlow.Bamler.Structure.centredBlowDownSubseqEntropy_four

/-! Binder-cycle audit. The constant closures of the binder statements and of the target
avoid the forbidden nodes (Prop 17.x, Cor 17.2, staged/uniform frontiers, the window Nash
transfer, the Prop 16.1 / Cor 16.2 frontiers) and the target's consumers
(`centredEntropy_fixedScale_tendsto_zero`, `CentredBlowDownEntropyStatement`). The binders
also avoid the target itself. The proof closure of the assembly avoids the consumers. -/

open Lean Elab Command

namespace ClaudeABlowDownSub002

/-- Names whose definitions are expanded in the closure. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `_private => true
  | _ => false

/-- The constant closure of `root`, through types, values and constructors; theorem proofs
are expanded only when `proofs` is set. -/
def closure (env : Environment) (root : Name) (proofs : Bool := false) : NameSet := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 2000000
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
    | .thmInfo t => if proofs then deps := deps ++ t.value.getUsedConstants
    | _ => pure ()
    for d in deps do
      if !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
  return seen

/-- Forbidden name fragments for the binder statements. -/
def forbidden : List String :=
  ["TwoSplitConeLinkCharts", "Prop173", "Prop17", "Cor172", "LimitRowWindowNashTransfer",
   "ConeChartsProduction", "Staged", "prop161_frontier", "cor162_canonical_frontier",
   "Unif", "Thm1528", "Thm1550", "Thm1560", "Thm1569",
   "centredEntropy_fixedScale_tendsto_zero", "CentredBlowDownEntropyStatement",
   "centredBlowDownEntropy_of_subseq"]

/-- Project closure members (roots `RicciFlow`, `Bamler`) containing a fragment. -/
def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n =>
    (n.getRoot == `RicciFlow || n.getRoot == `Bamler) && (n.toString.splitOn p).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoStatement,
      ``RicciFlow.Bamler.Structure.CentredBlowDownChartsStatement,
      ``RicciFlow.Bamler.Structure.CentredBlowDownSubseqEntropyStatement] do
    let s := closure env root
    let bad := forbidden.flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden hits {bad}"
    unless bad.isEmpty do throwError "forbidden name in closure of {root}: {bad}"
  for root in [``RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoStatement,
      ``RicciFlow.Bamler.Structure.CentredBlowDownChartsStatement] do
    let s := closure env root
    let self := hits s "CentredBlowDownSubseqEntropyStatement"
    logInfo m!"{root}: target in closure {self}"
    unless self.isEmpty do throwError "target in closure of binder {root}"
  let root := ``RicciFlow.Bamler.Structure.centredBlowDownSubseqEntropy_of_children
  let s := closure env root (proofs := true)
  let bad := ["centredEntropy_fixedScale_tendsto_zero", "CentredBlowDownEntropyStatement",
    "centredBlowDownEntropy_of_subseq"].flatMap (hits s)
  logInfo m!"{root}: proof closure size {s.size}; consumer hits {bad}"
  unless bad.isEmpty do throwError "consumer in proof closure of {root}: {bad}"

end ClaudeABlowDownSub002
