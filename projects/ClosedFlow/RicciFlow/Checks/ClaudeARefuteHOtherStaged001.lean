/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsStaged
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsProof
import RicciFlow.Bamler.Structure.WorkingAssumptionThree
import RicciFlow.Bamler.Structure.Prop173Corollaries
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric
import RicciFlow.Bamler.Structure.Prop161General

/-! # Scratch refute check: `Prop171OtherDimensionsStagedStatement 3`

Claude A, 2026-11-29. Binder-cycle audit (constant closure, theorem bodies included) of the
staged statement, its binders, and the pieces of the CSR n 3 route; positive control on the
banned `prop161_frontier`; truncation and `n = 2` collapse facts. Not a proof of the target. -/

open Lean Elab Command

namespace ClaudeARefuteHOtherStaged001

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
    | .thmInfo t => deps := deps ++ t.value.getUsedConstants
    | .opaqueInfo o => deps := deps ++ o.value.getUsedConstants
    | .inductInfo i => deps := deps ++ i.ctors.toArray
    | _ => pure ()
    for d in deps do
      if !seen.contains d then
        seen := seen.insert d
        stack := stack.push d
  return seen

/-- Forbidden for the staged statement and its binders. -/
def forbiddenStmt : List String :=
  ["Cor172", "CanonicalSplittingRegularityFour", "StarCoverUnif", "Prop171OtherDimensions",
   "LimitRowWindowNashTransfer", "prop161_frontier", "cor162_canonical_frontier", "Prop173",
   "WorkingAssumptionThree", "TwoSplitConeLinkCharts", "ConeChartsOfWorkingAssumptionThree",
   "Staged", "mono_delta"]

/-- Forbidden for the CSR n 3 route pieces (Prop 17.3 names are the intended route). -/
def forbiddenRoute : List String :=
  ["Cor172", "CanonicalSplittingRegularityFour", "StarCoverUnif", "Prop171OtherDimensions",
   "LimitRowWindowNashTransfer", "prop161_frontier", "cor162_canonical_frontier", "Staged",
   "ConeChartsOfWorkingAssumptionThree", "TwoSplitConeLinkCharts"]

def userName (n : Name) : Name := (privateToUserName? n).getD n

def hits (s : NameSet) (p : String) : List Name :=
  s.toList.filter fun n => ((userName n).toString.splitOn p).length > 1

def audit (roots : List Name) (forb : List String) : CommandElabM Unit := do
  let env ← getEnv
  let mut failed : List Name := []
  for root in roots do
    let s := (closure env root).toList.filter fun n => !root.isPrefixOf (userName n)
    let s := s.foldl NameSet.insert NameSet.empty
    let bad := forb.flatMap (hits s)
    logInfo m!"{root}: closure size {s.size}; forbidden hits {bad}; \
      CSR names {hits s "CanonicalSplittingRegularity"}"
    unless bad.isEmpty do failed := root :: failed
  unless failed.isEmpty do throwError "cyclic binder candidates in closures of {failed}"

#eval audit [``RicciFlow.Bamler.Structure.Prop171OtherDimensionsStagedStatement,
    ``RicciFlow.Bamler.Structure.EpsRegCodimTwoDomainStatement,
    ``RicciFlow.Bamler.Structure.WorkingAssumptionStatement,
    ``RicciFlow.Bamler.Structure.CanonicalSplittingRegularity,
    ``RicciFlow.Bamler.Structure.Thm1528NullSliceAEStatement,
    ``RicciFlow.Bamler.Structure.Thm1550Statement,
    ``RicciFlow.Bamler.Structure.Thm1560StaticStatement,
    ``RicciFlow.Bamler.Structure.Thm1569Statement,
    ``RicciFlow.Bamler.Structure.Prop171StatementGen] forbiddenStmt

#eval audit [``RicciFlow.Bamler.Structure.canonicalCodimTwoRegularity_frontier_viaGen,
    ``RicciFlow.Bamler.Structure.canonicalSplittingRegularity_two_of_codimTwo,
    ``RicciFlow.Bamler.Structure.nativeCodimTwoRegularity_euclidean,
    ``RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_of_native',
    ``RicciFlow.Bamler.Structure.unitTwoSplitStaticRadiusBound_of_selfsimilar,
    ``RicciFlow.Bamler.Structure.splitStaticRadiusBoundAllScales_of_unit,
    ``RicciFlow.Bamler.Structure.workingAssumptionThree_of_allScales_of_codimTwo,
    ``RicciFlow.Bamler.Structure.workingAssumptionThree_of_prop173,
    ``RicciFlow.Bamler.Structure.prop171CanonicalTransport,
    ``RicciFlow.Bamler.Structure.prop171_of_unitGen,
    ``RicciFlow.Bamler.Structure.prop171Gen_of_codimTwo_of_static] forbiddenRoute

-- Positive control: the walker sees the cyclic binder of the banned route.
#eval show CommandElabM Unit from do
  let env ← getEnv
  for root in [``RicciFlow.Bamler.Structure.prop161_frontier,
      ``RicciFlow.Bamler.Structure.cor162_canonical_frontier] do
    let h := hits (closure env root) "LimitRowWindowNashTransfer"
    logInfo m!"control {root}: LimitRowWindowNashTransfer hits {h}"
    if h.isEmpty then throwError "positive control failed for {root}"

end ClaudeARefuteHOtherStaged001

namespace RicciFlow.Bamler.Structure
universe u

/-- ℕ truncation: the level-3 Thm 15.50 premise has `k = 0` at `n = 2, 3`. -/
example : (2 : ℕ) - 3 = 0 ∧ (3 : ℕ) - 3 = 0 ∧ (2 : ℕ) - 2 = 0 := by decide

/-- At `n = 2` the static alternative of `CanonicalSplittingRegularity 2 3` has split index
`0`, so it already is the static alternative of Prop 17.1 (index `-1`). -/
theorem claudeA_csr23_static (h : CanonicalSplittingRegularity.{u} 2 3) :
    CanonicalStaticThreeSplitRegularity.{u} 2 := by
  intro Y
  obtain ⟨ε, hε, hh⟩ := h Y
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ _ D S hi hreg hflow K hK p T r hr hwin hN hst _hs
  exact hh M D S hi hreg hflow K hK p T r hr hwin hN
    (Or.inr ⟨hst, isStronglySplit_of_nonpos _ _ _ _ _ _ (by norm_num)⟩)

/-- So at `n = 2` the target follows from canonical Prop 16.1 and `CSR 2 3` alone; the
level-3 §15 premises are idle there. -/
example (h2 : CanonicalCodimTwoRegularity.{u} 2) (h : CanonicalSplittingRegularity.{u} 2 3) :
    Prop171StatementGen.{u} 2 :=
  prop171Gen_of_codimTwo_of_static h2 (claudeA_csr23_static h)

end RicciFlow.Bamler.Structure
