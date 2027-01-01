/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173ConeLinkStaged

/-! # Scratch refute check: binder-cycle audit of `SplitConeLimitStatement E 2 1 2`

Claude A, 2026-11-29. Not a proof of the target. -/

open Lean Elab Command

namespace ClaudeARefuteSplitCone001

def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `_private => true
  | _ => false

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

def forbidden : List String :=
  ["TwoSplitConeLinkCharts", "Prop173", "LimitRowWindowNashTransfer", "ConeChartsProduction",
   "Staged", "Thm1528", "Thm1550", "Thm1560", "Thm1569", "CanonicalSplittingRegularity"]

def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n => (n.toString.splitOn p).length > 1

#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.SplitConeLimitStatement,
      ``RicciFlow.Bamler.Structure.WorkingAssumptionStatement] do
    let s := closure env root
    let bad := forbidden.flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden hits {bad}; \
      WorkingAssumption names {hits s "WorkingAssumption"}"
    unless bad.isEmpty do throwError "cyclic binder candidate in closure of {root}: {bad}"

end ClaudeARefuteSplitCone001

namespace RicciFlow.Bamler.Structure

/-- At `E = ℝ⁴` the two arithmetic premises discharge, leaving exactly
`WorkingAssumptionStatement ℝ⁴ 2 → (row data) → Nonempty (SplitConeLimit 2 1 X y t)`. -/
example (h : SplitConeLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) 2 1 2)
    (hW : WorkingAssumptionStatement.{0} (EuclideanSpace ℝ (Fin 4)) 2) : True := by
  have _h' := h (by simp) rfl hW
  trivial

end RicciFlow.Bamler.Structure
