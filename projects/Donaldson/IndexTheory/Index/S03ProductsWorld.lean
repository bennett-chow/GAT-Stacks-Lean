import IndexTheory.Index.S03SupNorm
import Lean
import Mathlib.Tactic.Linter

/-!
# S03 products: one instance world and kernel-checked transport

Codex's completed carriers carry several syntactically different but definitionally equal instance
dictionaries (each Codex file has its own private `positiveSpinors`, `C6`, measurable-space and
carrier dictionaries). When the elaborator has to unify two of them, typically an instance
assigned by unification against one synthesized in the current file, it can take hundreds of
seconds. The kernel checks the same equalities in about a second. This file provides:

* **One shared world for the S03 product/Peetre modules.**
  - Scoped instances for `C6` and for the fibres of `complexCore C`.
  - `worldMeasurableSpace` (`borel`), to be made a local instance in each module.
  - Everything else comes from global instance synthesis. So all S03 product modules elaborate
    the same instance terms.
* **`kexact e`.** Close the goal with `e`, elaborated *without* expected type. The type of `e` and
  the goal are compared by the kernel (`Kernel.isDefEq`), not by the elaborator.
* **`kapp% c [a₁, …, aₙ]`.** Apply the constant `c` to explicit arguments, each elaborated
  without expected type.
  - Implicit and instance arguments are filled by structural matching of binder types against
    argument types; instance arguments still open are synthesized.
  - Nothing is unified: the kernel checks the term when the declaration is added.
  - This is the pattern of Codex's own assembly elaborators and of
    `S03C0Kernel.kernelApp%`, re-implemented here so that this module has no dependency on the
    C⁰ modules.

Neither tool proves anything by itself: every generated term is checked by the kernel.
-/
noncomputable section
namespace IndexTheory.Index.S03Products
open Lean Meta Elab Term Tactic

/-- Close the main goal with a term elaborated without expected type, comparing its type with
the goal by `Kernel.isDefEq`. -/
elab "kexact " e:term : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let v ← Term.elabTermAndSynthesize e none
  let v ← instantiateMVars v
  if v.hasExprMVar then throwError "kexact: unassigned metavariables in the term"
  let ty ← instantiateMVars (← inferType v)
  match Kernel.isDefEq (← getEnv) (← getLCtx) ty tgt with
  | .ok true => goal.assign v; replaceMainGoal []
  | .ok false => throwError "kexact: the kernel rejects{indentExpr ty}\nagainst{indentExpr tgt}"
  | .error _ => throwError "kexact: kernel exception"

/-- Assign the metavariables of `pat` by structural matching against `e`: applications are
matched argument-wise only when they have the same head constant (or local) and arity; a
metavariable is assigned the corresponding subterm. Mismatches are ignored; the kernel checks the
final term. -/
partial def matchAssign (pat e : Expr) : MetaM Unit := do
  let pat ← instantiateMVars pat
  if !pat.hasExprMVar then return
  if pat.isMVar then
    let m := pat.mvarId!
    unless ← m.isAssigned do
      let lctx := (← m.getDecl).lctx
      if e.hasFVar then
        let fvs := (collectFVars {} e).fvarIds
        if fvs.any (fun fv => !lctx.contains fv) then return
      let mt ← instantiateMVars (← m.getType)
      let et ← inferType e
      if mt.isSort then
        discard <| isDefEq mt et
      else if mt.hasExprMVar then
        matchAssign mt et
      m.assign e
    return
  match pat, e with
  | .app .., .app .. =>
      let pf := pat.getAppFn
      let ef := e.getAppFn
      let pa := pat.getAppArgs
      let ea := e.getAppArgs
      if pf.isConst && ef.isConst && pf.constName! == ef.constName! && pa.size == ea.size then
        for i in [0:pa.size] do
          matchAssign pa[i]! ea[i]!
      else if pf.isFVar && pf == ef && pa.size == ea.size then
        for i in [0:pa.size] do
          matchAssign pa[i]! ea[i]!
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

/-- `kapp% c [a₁, …, aₙ]`: see the module docstring. -/
elab "kapp% " c:ident " [" args:term,* "]" : term => do
  let cn ← realizeGlobalConstNoOverloadWithInfo c
  let info ← getConstInfo cn
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let fn := Lean.mkConst cn lvls
  let mut ty := info.type.instantiateLevelParams info.levelParams lvls
  let mut vals : Array Expr := #[]
  let mut pending : Array (Expr × Expr) := #[]
  let mut insts : Array Expr := #[]
  let argStx := args.getElems
  let mut k := 0
  while ty.isForall && k < argStx.size do
    let .forallE _ d b bi := ty | unreachable!
    let v ← if bi.isExplicit then do
        let a ← elabTerm argStx[k]! none
        synthesizeSyntheticMVarsNoPostponing
        let a ← instantiateMVars a
        k := k + 1
        pending := pending.push (d, ← inferType a)
        pure a
      else do
        let m ← mkFreshExprMVar d
        if bi.isInstImplicit then insts := insts.push m
        pure m
    vals := vals.push v
    ty := b.instantiate1 v
  unless k == argStx.size do throwError "kapp%: too many arguments"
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
    throwError "kapp%: unassigned arguments of types {tys}"
  let t ← Core.betaReduce (← instantiateMVars (← inferType r))
  mkExpectedTypeHint r t

open Bundle DifferentialGeometry IndexTheory.Index.Spin4 MetricComplexTwoForm4
open scoped Manifold ContDiff

/-- The shared normed group on `C6`. -/
scoped instance c6NormedAddCommGroup : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))

/-- The shared inner product on `C6`. -/
scoped instance c6InnerProductSpace : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))

/-- The shared normed group on the fibres of Codex's metric C6 bundle `complexCore C`. -/
scoped instance exteriorFiberNormed {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι : Type*} (C : SpinCCocycle4 I M ι) (x : M) :
    NormedAddCommGroup ((complexCore C).Fiber x) :=
  MetricComplexTwoForm4.fiberNormedAddCommGroup C x

/-- The shared inner product on the fibres of Codex's metric C6 bundle `complexCore C`. -/
scoped instance exteriorFiberInner {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ι : Type*} (C : SpinCCocycle4 I M ι) (x : M) :
    InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  MetricComplexTwoForm4.fiberInnerProductSpace C x

/-- The shared Borel measurable structure (made a local instance in each S03 product module, as
Codex does with its private `borel` instances). -/
@[reducible] def worldMeasurableSpace {M : Type*} [TopologicalSpace M] : MeasurableSpace M :=
  borel M

theorem worldBorelSpace {M : Type*} [TopologicalSpace M] :
    @BorelSpace M _ worldMeasurableSpace :=
  letI : MeasurableSpace M := worldMeasurableSpace
  ⟨rfl⟩

end IndexTheory.Index.S03Products
#lint- only unusedArguments simpNF checkType synTaut
