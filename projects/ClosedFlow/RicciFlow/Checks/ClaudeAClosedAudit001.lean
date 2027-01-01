/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentChildren
import RicciFlow.Bamler.Structure.LimitRowWorldlineTransportChildren
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitTdrrmProved
import RicciFlow.Bamler.Structure.LimitRowSpacetimeWholeSequencePrimeProved
import RicciFlow.Bamler.MetricFlow.ParabolicLimitTheorem924

/-! # Check: forbidden names inside the closures of three `_closed`/children consumers

`#print axioms` for `thm1560RicciFlat_of_localCharts_closed`,
`centredLimitPastRicciFlat_of_children_closed` and `limitRowWorldlineTransport_of_children`,
then a transitive constant-closure scan (types, values, proofs, constructors) of each,
reporting every constant whose name contains a forbidden fragment (case-insensitive, after
erasing `uniform`), with a parent through which it was reached, its kind, and the number of
explicit binders of its type (not unfolded) headed by a `…Statement…` constant (open binders).
Each hit is looked up in `table` and must lie in the closure of its class root; an unlisted hit
or a misclassified one fails the check.

Targets: none of the three is hypothesis-free. `thm1560RicciFlat_of_localCharts_closed` is
`_closed` with one open binder (`hlc : LimitRowLocalChartsAlongStatement`);
`centredLimitPastRicciFlat_of_children_closed` is `_closed` with five open binders (`hcpt`,
`hclaim`, `hbent`, `hbstat`, `hbase`) and discharges `hlc` by `limitRowLocalChartsAlong_glue`;
`limitRowWorldlineTransport_of_children` is an open-binder variant (`hW`). Their axioms are
`[propext, Classical.choice, Quot.sound]`.

Classification (25 hits, the same 25 for each target, all kernel-proved constants, no `_closed`
names among them; every hit also lies in the closure of `limitRowRegularStar`):

| hit (suffix) | kind | root class |
|---|---|---|
| `LimitRowWindowNashTransferAtStatement` (+ `_proof_1..3`) | def/thm | limitRowRegularStar route |
| `NashTransferCoreStatement'._proof_1..3` | thm | limitRowRegularStar route |
| `NashTransferEntropyConvergenceStatement'` (+ `_proof_1..3`) | def/thm |
  limitRowRegularStar route |
| `nashTransferEntropyConvergence'` (hypothesis-free) | thm | limitRowRegularStar route |
| `limitRowWindowNashTransferAt_of_smallScale` (binder `hc`) | thm |
  limitRowRegularStar route |
| `limitRowWindowRadiusTransferAt_of_nashTransfer` (binder `hnash`) | thm |
  limitRowRegularStar route |
| `NashBootstrap` private `instBorelSpace_ricciFlow`, `instMeasurableSpace_ricciFlow` | thm/def |
  limitRowRegularStar route (lexical: `hBoot` inside `NashBootstrap`) |
| Mathlib `IsUnifLocDoublingMeasure.vitaliFamily`,
  `isUnifLocDoublingMeasureOfIsAddHaarMeasure` | def/thm |
  limitRowRegularStar route (lexical: Mathlib `UnifLocDoubling`) |
| `exists_unified_chartFlow` (+ private `_data_inf`) | thm |
  limitRowRegularStar route (lexical: `unified`; also in the other three roots' closures) |
| private `UnifRStar`, `unifRStar_of_isCompact`, `unifRStar_unique` | def/thm | thm924 UnifRStar |
| private `NoncollapsedRFLimitTdrrmRadiusModulus…local_time_comparison'` | thm |
  proved Tdrrm (C) |
| private `NoncollapsedRFLimitTdrrmUnique…chart_spatial_proximity'` | thm | proved Tdrrm (C) |

No hit is classified `WholeSequence′ (B)`; no hit is unclassified.
-/

set_option autoImplicit false

open RicciFlow.Bamler.Structure

#print axioms thm1560RicciFlat_of_localCharts_closed
#print axioms centredLimitPastRicciFlat_of_children_closed
#print axioms limitRowWorldlineTransport_of_children

open Lean Elab Command Meta

namespace ClaudeAClosedAudit001

/-- Names whose definitions and proofs are expanded in the closure. -/
def expandable (n : Name) : Bool :=
  match n.getRoot with
  | `RicciFlow => true
  | `DifferentialGeometry => true
  | `Bamler => true
  | `_private => true
  | _ => false

/-- The constant closure of `root` with, for each member, a parent it was reached from. -/
def closure (env : Environment) (root : Name) : NameMap Name := Id.run do
  let mut seen : NameMap Name := ({} : NameMap Name).insert root root
  let mut stack : Array Name := #[root]
  let mut fuel : Nat := 4000000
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
        seen := seen.insert d n
        stack := stack.push d
  return seen

/-- Forbidden name fragments, lower case. -/
def forbidden : List String :=
  ["nashtransfer", "noncollapsedrflimit", "unif", "hcharts", "prop173", "prop17_3", "hother",
   "prop161_frontier", "cor162_canonical_frontier", "box210nullevery", "hboot"]

/-- Whether `n` contains a forbidden fragment (case-insensitive, `uniform` erased). -/
def isHit (n : Name) : Bool :=
  let s := (n.toString.toLower.replace "uniform" "")
  forbidden.any fun p => (s.splitOn p).length > 1

/-- Kind of a constant. -/
def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "AXIOM"
  | .quotInfo _ => "quot"

/-- Explicit binders of `ty` (not unfolded) whose type is headed by a `…Statement…` constant:
the open-binder count. -/
def stmtBinders (ty : Expr) : MetaM Nat :=
  forallTelescope ty fun xs _ => do
    let mut k := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      let isStmt := match d.type.getAppFn.constName? with
        | some c => (c.toString.splitOn "Statement").length > 1
        | none => false
      if d.binderInfo.isExplicit && isStmt then k := k + 1
    return k

/-- The root classes, each with the proved root constant whose closure must contain the hit. -/
def classRoots : List (String × Name) :=
  [("limitRowRegularStar route", ``limitRowRegularStar),
   ("thm924 UnifRStar", ``Bamler.MetricFlow.SmoothConvergence.thm924),
   ("proved Tdrrm (C)", ``noncollapsedRFLimitTdrrm),
   ("WholeSequence′ (B)", ``limitRowSpacetimeWholeSequence')]

/-- The classification table (see the module docstring): name suffix ↦ root class. -/
def table : List (String × String) :=
  let star := "limitRowRegularStar route"
  let s := "RicciFlow.Bamler.Structure."
  [(s ++ "LimitRowWindowNashTransferAtStatement", star),
   (s ++ "LimitRowWindowNashTransferAtStatement._proof_1", star),
   (s ++ "LimitRowWindowNashTransferAtStatement._proof_2", star),
   (s ++ "LimitRowWindowNashTransferAtStatement._proof_3", star),
   (s ++ "NashTransferCoreStatement'._proof_1", star),
   (s ++ "NashTransferCoreStatement'._proof_2", star),
   (s ++ "NashTransferCoreStatement'._proof_3", star),
   (s ++ "NashTransferEntropyConvergenceStatement'", star),
   (s ++ "NashTransferEntropyConvergenceStatement'._proof_1", star),
   (s ++ "NashTransferEntropyConvergenceStatement'._proof_2", star),
   (s ++ "NashTransferEntropyConvergenceStatement'._proof_3", star),
   (s ++ "nashTransferEntropyConvergence'", star),
   (s ++ "limitRowWindowNashTransferAt_of_smallScale", star),
   (s ++ "limitRowWindowRadiusTransferAt_of_nashTransfer", star),
   ("NashBootstrap.0.RicciFlow.Bamler.Entropy.instBorelSpace_ricciFlow", star),
   ("NashBootstrap.0.RicciFlow.Bamler.Entropy.instMeasurableSpace_ricciFlow", star),
   ("IsUnifLocDoublingMeasure.vitaliFamily", star),
   ("MeasureTheory.Measure.isUnifLocDoublingMeasureOfIsAddHaarMeasure", star),
   ("Exponential.exists_unified_chartFlow", star),
   ("Exponential.exists_unified_chartFlow_data_inf", star),
   ("SmoothConvergence.UnifRStar", "thm924 UnifRStar"),
   ("SmoothConvergence.unifRStar_of_isCompact", "thm924 UnifRStar"),
   ("SmoothConvergence.unifRStar_unique", "thm924 UnifRStar"),
   ("NoncollapsedRFLimitTdrrmRadiusModulus.0.RicciFlow.Bamler.Structure.local_time_comparison'",
     "proved Tdrrm (C)"),
   ("NoncollapsedRFLimitTdrrmUnique.0.RicciFlow.Bamler.Structure.chart_spatial_proximity'",
     "proved Tdrrm (C)")]

/-- The class of `n` in `table` (match on the full name or a `.`-separated suffix). -/
def classOf (n : Name) : Option String :=
  let t := n.toString
  (table.find? fun (k, _) => t == k || t.endsWith ("." ++ k)).map (·.2)

#eval show CommandElabM Unit from do
  let env ← getEnv
  let classSets := classRoots.map fun (c, r) => (c, closure env r)
  for (c, r) in classRoots do
    logInfo m!"class root {c}: {r}; axioms {← liftCoreM <| collectAxioms r}"
  for root in [``thm1560RicciFlat_of_localCharts_closed,
      ``centredLimitPastRicciFlat_of_children_closed,
      ``limitRowWorldlineTransport_of_children] do
    let s := closure env root
    let hits := s.toList.filter fun (n, _) => isHit n
    let mut lines : Array MessageData := #[]
    for (n, p) in hits do
      let some ci := env.find? n | continue
      if kind ci == "AXIOM" then throwError "axiom in closure of {root}: {n}"
      let k ← liftTermElabM <| stmtBinders ci.type
      let mem := classSets.filterMap fun (c, cs) => if cs.contains n then some c else none
      let some c := classOf n | throwError "unclassified hit in closure of {root}: {n}"
      unless mem.contains c do throwError "{n} classified {c} but not in that root's closure"
      let closedTag := if (n.toString.splitOn "_closed").length > 1 then "_closed" else "plain"
      lines := lines.push m!"HIT {n} | {kind ci} | {closedTag} | stmtBinders {k} | class {c} \
        | in {mem} | via {p}"
    logInfo m!"{root}: closure size {s.size}; hits {hits.length}\n\
      {MessageData.joinSep lines.toList "\n"}"

end ClaudeAClosedAudit001
