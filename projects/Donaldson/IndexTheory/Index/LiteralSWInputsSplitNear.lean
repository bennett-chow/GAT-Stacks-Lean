import IndexTheory.Index.LiteralSWInputsH4Bound4Near
import Mathlib.Tactic.Linter

/-!
# The literal inputs split into S02 and S03/S06

`LiteralSWInputsH4Bound4Near.literalS02GS03BS06 (geometry)` has the form `S02 ∧ E`. Here `S02` is
the Gårding inequality plus injectivity of the literal Coulomb d⁺ (it depends only on the
geometry), and `E` is `∃ β u, S03 ∧ ∀ T3 hr hl, S06`. This file generates:
- `literalS02Near (geometry)`, the first conjunct;
- `literalS03S06Near (geometry)`, the second conjunct;
- `literalS02GS03BS06Near_of_split (geometry) : literalS02Near → literalS03S06Near → literalS02GS03BS06`.

Both definitions are read off the value of the original predicate, so they are syntactically its
conjuncts.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.LiteralSWInputsSplitNear

open Lean Meta Elab Command

/-- Generate `literalS02Near`, `literalS03S06Near` and `literalS02GS03BS06Near_of_split`. -/
elab "define_split_inputs" : command => do
  liftTermElabM do
    let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
    let pInfo ← getConstInfo ``LiteralSWInputsH4Bound4Near.literalS02GS03BS06
    let ns ← getCurrNamespace
    let n02 := ns ++ `literalS02Near
    let n36 := ns ++ `literalS03S06Near
    let nThm := ns ++ `literalS02GS03BS06Near_of_split
    let levels := info.levelParams.map Level.param
    unless pInfo.levelParams == info.levelParams do throwError "Unexpected universe parameters"
    let decls ← forallTelescope info.type fun xs _ => do
      let n := xs.size
      let conn := xs[n-8]!
      let params := (xs.extract 0 (n-7)).filter (· != conn)
      let body := (pInfo.value!.instantiateLevelParams pInfo.levelParams levels).beta params
      unless body.isAppOfArity ``And 2 do throwError "Expected `And s02 (∃ β u, …)`"
      let s02 := body.getAppArgs[0]!
      let e36 := body.getAppArgs[1]!
      let v02 ← mkLambdaFVars params s02
      let v36 ← mkLambdaFVars params e36
      let ty ← mkForallFVars params (mkSort Level.zero)
      let a02 := mkAppN (mkConst n02 levels) params
      let a36 := mkAppN (mkConst n36 levels) params
      let whole := mkAppN (mkConst pInfo.name levels) params
      let thm ← withLocalDeclD `h02 a02 fun h02 => withLocalDeclD `h36 a36 fun h36 => do
        let prf := mkAppN (mkConst ``And.intro) #[s02, e36, h02, h36]
        return (← mkForallFVars (params ++ #[h02, h36]) whole,
          ← mkLambdaFVars (params ++ #[h02, h36]) prf)
      return (v02, v36, ty, thm)
    let (v02, v36, ty, (thmType, thmValue)) := decls
    for e in [v02, v36, ty, thmType, thmValue] do
      if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
    let d02 : DefinitionVal := {name := n02, levelParams := info.levelParams, type := ty, value := v02, hints := .regular 0, safety := .safe}
    addDecl (.defnDecl d02)
    let d36 : DefinitionVal := {name := n36, levelParams := info.levelParams, type := ty, value := v36, hints := .regular 0, safety := .safe}
    addDecl (.defnDecl d36)
    let dthm : TheoremVal := {name := nThm, levelParams := info.levelParams, type := thmType, value := thmValue}
    addDecl (.thmDecl dthm)

/- `literalS02Near`, `literalS03S06Near` and `literalS02GS03BS06Near_of_split`. -/
define_split_inputs

end IndexTheory.Index.LiteralSWInputsSplitNear
#lint- only unusedArguments simpNF checkType synTaut
