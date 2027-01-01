import Lean
import Mathlib.Tactic.Linter

/-!
# S03 products: `kclose`, a kernel-checked `exact` with an auxiliary lemma

`kclose e` closes the goal with `e`.
- `e` is elaborated without expected type.
- Its type and the goal are compared by `Kernel.isDefEq`, as in `S03ProductsWorld.kexact`.

In addition, `kclose` wraps the proof into an auxiliary lemma (`Lean.Meta.mkAuxTheorem`) and assigns
the goal the small application of that lemma.

Why: when a declaration elaborated under `variable`s receives a large kernel-built proof term,
Lean's section-variable usage check (`Expr.containsFVar` on the value) traverses the shared term
without a cache and can take minutes. The auxiliary lemma is added by `addDecl` (kernel-checked).
Its closure is computed with a cache, and the remaining value is a short application.
-/
namespace IndexTheory.Index.S03Products
open Lean Meta Elab Term Tactic

/-- Close the main goal with a term elaborated without expected type. The types are compared by
`Kernel.isDefEq`, and the proof is stored as an auxiliary lemma. -/
elab "kclose " e:term : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let v ← Term.elabTermAndSynthesize e none
  let v ← instantiateMVars v
  if v.hasExprMVar then throwError "kclose: unassigned metavariables in the term"
  let ty ← instantiateMVars (← inferType v)
  match Kernel.isDefEq (← getEnv) (← getLCtx) ty tgt with
  | .ok true =>
    let p ← mkAuxTheorem tgt v (zetaDelta := true)
    goal.assign p
    replaceMainGoal []
  | .ok false => throwError "kclose: the kernel rejects{indentExpr ty}\nagainst{indentExpr tgt}"
  | .error _ => throwError "kclose: kernel exception"

end IndexTheory.Index.S03Products
#lint- only unusedArguments simpNF checkType synTaut
