import IndexTheory.Index.LiteralSWInputsSplitNear
import Mathlib.Tactic.Linter

/-!
# S03 and S06 separated, at the zero background

`LiteralSWInputsSplitNear.literalS03S06Near (geometry)` is `∃ β u, S03 β u ∧ ∀ T3 hr hl, S06 β u T3`,
where β is the background real H4 one-form and u the base spinor of the literal SW maps. The
literal chain holds for every β and u, so we may take β = 0 and u = 0: the unperturbed SW equations
at the reference connection. This file generates:
- `literalS03Zero (geometry)`: the uniform coefficient-H4 bound for β = 0, u = 0;
- `literalS06Zero (geometry)`: for every Coulomb inverse, orientability near compact sets, for β = 0, u = 0;
- `literalS03S06Near_of_zero (geometry) : literalS03Zero → literalS06Zero → literalS03S06Near`.

The two predicates are the conjuncts of the original body with both existential motives
instantiated at `0`. So S03 and S06 become independent inputs.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.LiteralSWInputsSplitZero

open Lean Meta Elab Command

/-- Split `∃ x, body` into its binder type and motive. -/
private def splitExists (e : Expr) : MetaM (Expr × Expr) := do
  unless e.isAppOfArity ``Exists 2 do throwError "Expected an existential"
  return (e.getAppArgs[0]!, e.getAppArgs[1]!)

/-- `0 : T`, with the `Zero` instance synthesized. -/
private def mkZeroOf (T : Expr) : MetaM Expr := do
  let lvl ← getDecLevel T
  let inst ← synthInstance (mkApp (mkConst ``Zero [lvl]) T)
  return mkAppN (mkConst ``Zero.zero [lvl]) #[T, inst]

/-- Generate `literalS03Zero`, `literalS06Zero` and `literalS03S06Near_of_zero`. -/
elab "define_zero_split" : command => do
  liftTermElabM do
    let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
    let pInfo ← getConstInfo ``LiteralSWInputsSplitNear.literalS03S06Near
    let ns ← getCurrNamespace
    let n3 := ns ++ `literalS03Zero
    let n6 := ns ++ `literalS06Zero
    let nThm := ns ++ `literalS03S06Near_of_zero
    let levels := info.levelParams.map Level.param
    unless pInfo.levelParams == info.levelParams do throwError "Unexpected universe parameters"
    let decls ← forallTelescope info.type fun xs _ => do
      let n := xs.size
      let conn := xs[n-8]!
      let params := (xs.extract 0 (n-7)).filter (· != conn)
      let body := (pInfo.value!.instantiateLevelParams pInfo.levelParams levels).beta params
      let (tyB, motB) ← splitExists body
      let zB ← mkZeroOf tyB
      let exU := (motB.bindingBody!.instantiate1 zB)
      let (tyU, motU) ← splitExists exU
      let zU ← mkZeroOf tyU
      let innerAt := motU.bindingBody!.instantiate1 zU
      unless innerAt.isAppOfArity ``And 2 do throwError "Expected `S03 ∧ S06`"
      let s3 := innerAt.getAppArgs[0]!
      let s6 := innerAt.getAppArgs[1]!
      let v3 ← mkLambdaFVars params s3
      let v6 ← mkLambdaFVars params s6
      let ty ← mkForallFVars params (mkSort Level.zero)
      let a3 := mkAppN (mkConst n3 levels) params
      let a6 := mkAppN (mkConst n6 levels) params
      let whole := mkAppN (mkConst pInfo.name levels) params
      let thm ← withLocalDeclD `h3 a3 fun h3 => withLocalDeclD `h6 a6 fun h6 => do
        let both := mkAppN (mkConst ``And.intro) #[s3, s6, h3, h6]
        let lU ← getLevel tyU
        let introU := mkAppN (mkConst ``Exists.intro [lU]) #[tyU, motU, zU, both]
        let lB ← getLevel tyB
        let introB := mkAppN (mkConst ``Exists.intro [lB]) #[tyB, motB, zB, introU]
        return (← mkForallFVars (params ++ #[h3, h6]) whole,
          ← mkLambdaFVars (params ++ #[h3, h6]) introB)
      return (v3, v6, ty, thm)
    let (v3, v6, ty, (thmType, thmValue)) := decls
    for e in [v3, v6, ty, thmType, thmValue] do
      if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
    let d3 : DefinitionVal := {name := n3, levelParams := info.levelParams, type := ty, value := v3, hints := .regular 0, safety := .safe}
    addDecl (.defnDecl d3)
    let d6 : DefinitionVal := {name := n6, levelParams := info.levelParams, type := ty, value := v6, hints := .regular 0, safety := .safe}
    addDecl (.defnDecl d6)
    let dthm : TheoremVal := {name := nThm, levelParams := info.levelParams, type := thmType, value := thmValue}
    addDecl (.thmDecl dthm)

/- `literalS03Zero`, `literalS06Zero` and `literalS03S06Near_of_zero`. -/
define_zero_split

end IndexTheory.Index.LiteralSWInputsSplitZero
#lint- only unusedArguments simpNF checkType synTaut
