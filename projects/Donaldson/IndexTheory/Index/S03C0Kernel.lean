import Lean
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.Linter

/-!
# S03 C⁰: kernel-checked application

Codex's completed carriers carry several syntactically different (but definitionally equal)
instance dictionaries; asking the elaborator to unify them is very slow (hundreds of seconds),
while the kernel checks the same equalities in seconds. Following the pattern of Codex's own
assembly elaborators (`storedSlice%`, `completeOriginalResidual%`, ...), this file provides:

* `kernelApp% c [a₁, …, aₙ]`: apply the constant `c` to explicit arguments `aᵢ`, each elaborated
  without expected type. Implicit and instance arguments are filled by *structural* matching of
  the binder types against the argument types (first match wins; an assignment is skipped if it
  would capture a local variable); instance arguments still open are synthesized. No unification
  of the remaining parts is attempted: the kernel checks the application when the declaration is
  added. If fewer than all explicit arguments are given, the result is a partial application.
  The result carries its beta-reduced type (with `(x, y).1`, `(x, y).2` reduced) as an
  expected-type hint.
* `contDiffFn% h` / `continuousFn% h`: the function `f` of `h : ContDiff 𝕜 n f` /
  `h : Continuous f`, exactly as it occurs in the type of `h`.

Nothing here is a proof step: these are term-construction tools, and every generated term is
checked by the kernel.
-/

namespace IndexTheory.Index.S03C0
open Lean Meta Elab Term

/-- Assign the metavariables of `pat` by structural matching against `e`: applications are
only matched when they have the same head constant (or local) and arity, and a metavariable is
only assigned a term whose type is its own (syntactically, or by `isDefEq` at instance
transparency; universe levels of type metavariables are fixed by `isDefEq` on the sorts). A Miller pattern `?m x₁ … xₙ` (distinct local variables) is
assigned `fun x₁ … xₙ => e`. Mismatches are ignored; the kernel checks the final term. -/
partial def matchAssign (pat e : Expr) : MetaM Unit := do
  let pat ← instantiateMVars pat
  if !pat.hasExprMVar then return
  if pat.isMVar then
    let m := pat.mvarId!
    unless ← m.isAssigned do
      let lctx := (← m.getDecl).lctx
      if e.hasFVar then
        let fvs := (Lean.collectFVars {} e).fvarIds
        unless fvs.all lctx.contains do return
      let mt ← instantiateMVars (← m.getType)
      let et ← instantiateMVars (← inferType e)
      if mt.isSort then
        unless ← isDefEq mt et do return
      else
        if mt.hasExprMVar then matchAssign mt et
        let mt ← instantiateMVars mt
        unless mt == et do
          if mt.hasExprMVar then return
          unless ← withTransparency .instances (isDefEq mt et) do return
      m.assign e
    return
  -- higher-order (Miller) pattern `?m x₁ … xₙ` with distinct local variables
  let pargs := pat.getAppArgs
  if pat.getAppFn.isMVar && pargs.size > 0 && pargs.all Expr.isFVar &&
      (pargs.toList.map Expr.fvarId!).eraseDups.length == pargs.size then
    let m := pat.getAppFn.mvarId!
    unless ← m.isAssigned do
      let v ← mkLambdaFVars pat.getAppArgs e
      let lctx := (← m.getDecl).lctx
      if v.hasFVar then
        let fvs := (Lean.collectFVars {} v).fvarIds
        unless fvs.all lctx.contains do return
      m.assign v
    return
  match pat, e with
  | .app .., .app .. =>
      let pf := pat.getAppFn
      let ef := e.getAppFn
      let sameHead := match pf, ef with
        | .const n _, .const n' _ => n == n'
        | .fvar i, .fvar j => i == j
        | _, _ => false
      if sameHead && pat.getAppNumArgs == e.getAppNumArgs then
        for x in pat.getAppArgs, y in e.getAppArgs do
          matchAssign x y
  | .forallE _ d b _, .forallE n d' b' bi =>
      matchAssign d d'
      withLocalDecl n bi d' fun x => matchAssign (b.instantiate1 x) (b'.instantiate1 x)
  | .lam _ d b _, .lam n d' b' bi =>
      matchAssign d d'
      withLocalDecl n bi d' fun x => matchAssign (b.instantiate1 x) (b'.instantiate1 x)
  | .mdata _ p, _ => matchAssign p e
  | _, .mdata _ x => matchAssign pat x
  | .proj _ i p, .proj _ j x => if i == j then matchAssign p x
  | _, _ => pure ()

/-- The core of `kernelApp%`: apply the constant `cn` to the explicit arguments `args` (already
elaborated), filling implicit and instance arguments by `matchAssign` and instance synthesis.
Returns the application with its beta-reduced type as an expected-type hint. -/
def kernelAppExprs (cn : Name) (args : Array Expr) : MetaM Expr := do
  let info ← getConstInfo cn
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let fn := Lean.mkConst cn lvls
  let mut ty := info.type.instantiateLevelParams info.levelParams lvls
  let mut vals : Array Expr := #[]
  let mut pending : Array (Expr × Expr) := #[]
  let mut insts : Array Expr := #[]
  let mut k := 0
  while ty.isForall && k < args.size do
    let .forallE _ d b bi := ty | unreachable!
    let v ← if bi.isExplicit then do
        let a := args[k]!
        k := k + 1
        pending := pending.push (d, ← inferType a)
        pure a
      else do
        let m ← mkFreshExprMVar d
        if bi.isInstImplicit then insts := insts.push m
        pure m
    vals := vals.push v
    ty := b.instantiate1 v
  unless k == args.size do throwError "kernelApp%: too many arguments"
  for (p, t) in pending do
    matchAssign (← instantiateMVars p) t
  for m in insts do
    let m ← instantiateMVars m
    if m.isMVar then
      let t ← instantiateMVars (← m.mvarId!.getType)
      if let some i ← (try synthInstance? t catch _ => pure none) then
        unless ← m.mvarId!.isAssigned do m.mvarId!.assign i
  for (p, t) in pending do
    matchAssign (← instantiateMVars p) t
  let r ← instantiateMVars (mkAppN fn vals)
  if r.hasExprMVar then
    let ms ← getMVars r
    let tys ← ms.mapM fun m => do instantiateMVars (← m.getType)
    throwError "kernelApp%: unassigned arguments of types {tys}"
  let t ← Core.betaReduce (← instantiateMVars (← inferType r))
  let t := t.replace fun x =>
    if x.isAppOfArity ``Prod.fst 3 && (x.getArg! 2).isAppOfArity ``Prod.mk 4 then
      some ((x.getArg! 2).getArg! 2)
    else if x.isAppOfArity ``Prod.snd 3 && (x.getArg! 2).isAppOfArity ``Prod.mk 4 then
      some ((x.getArg! 2).getArg! 3)
    else none
  mkExpectedTypeHint r t

/-- `kernelApp% c [a₁, …, aₙ]`; see the module docstring. -/
elab "kernelApp% " c:ident " [" args:term,* "]" : term => do
  let cn ← realizeGlobalConstNoOverloadWithInfo c
  let mut vals : Array Expr := #[]
  for s in args.getElems do
    let a ← elabTerm s none
    synthesizeSyntheticMVarsNoPostponing
    vals := vals.push (← instantiateMVars a)
  kernelAppExprs cn vals

/-- The function `f` of a proof `h : ContDiff 𝕜 n f`, as it occurs in the type of `h`. -/
elab "contDiffFn% " ht:term : term => do
  let h ← elabTerm ht none
  let ty ← whnfR (← instantiateMVars (← inferType h))
  unless ty.isAppOfArity ``ContDiff 10 do throwError "contDiffFn%: expected a ContDiff proof"
  return ty.getAppArgs[9]!

/-- The function `f` of a proof `h : Continuous f`, as it occurs in the type of `h`. -/
elab "continuousFn% " ht:term : term => do
  let h ← elabTerm ht none
  let ty ← whnfR (← instantiateMVars (← inferType h))
  unless ty.isAppOfArity ``Continuous 5 do throwError "continuousFn%: expected a Continuous proof"
  return ty.getAppArgs[4]!

end IndexTheory.Index.S03C0
#lint- only unusedArguments simpNF checkType synTaut
