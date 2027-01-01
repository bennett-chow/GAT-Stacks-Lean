import IndexTheory.Index.OriginalPhaseInteriorModel
import IndexTheory.Index.SWSelfPhaseDimension4
import IndexTheory.Index.SWReducibleExcisionGraph4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.SWOriginalInteriorModel4
/- The accepted actual self-phase theorem already supplies the named reference
index and both original curvature maps. Match its first residual map to the
literal 31-argument excision geometry and apply the generic proved model. -/
open Lean Meta Elab Command in
elab "derive_actual_original_interior_model " target:ident : command => do
  liftTermElabM do
    let original ← getConstInfo ``SWSelfPhaseDimension4.positive_self_phase_kernel_dimensions_of_hodge_inverse
    let graph ← getConstInfo ``SWReducibleExcisionGraph4.positive_reducible_excision_graph_of_hodge_inverse
    let generic ← getConstInfo ``OriginalPhaseInteriorModel.actual_interior_model
    let some body := original.value? true | throwError "Expected proved actual self-phase dimension"
    let some graphBody := graph.value? | throwError "Expected actual complete original geometry"
    let count ← lambdaTelescope graphBody fun xs _ => pure xs.size
    let (value,type) ← lambdaTelescope body fun all package => do
      unless all.size==count+4 && package.isAppOfArity ``And.intro 4 do
        throwError "Expected original geometry, connectedness and SAME three T3 arguments"
      let pp := package.getAppArgs
      let phaseArgs := pp[2]!.getAppArgs
      unless phaseArgs.size==26 do throwError "Expected genuine self-phase reference index"
      let mut g := graphBody
      for a in all[:count] do
        unless g.isLambda do throwError "Expected exact original geometry"
        g := g.bindingBody!.instantiate1 a
      let gd := g.getAppArgs
      unless gd.size==31 do throwError "Expected original excision's 31 arguments"
      unless ← isDefEq gd[19]! phaseArgs[15]! do throwError "Different original Dirac equation"
      unless ← isDefEq gd[20]! phaseArgs[16]! do throwError "Different original curvature residual"
      let actual := mkAppN (mkConst original.name (original.levelParams.map Level.param)) all
      let selfData := mkAppN (mkConst ``And.left) #[pp[0]!,pp[1]!,actual]
      let positions := #[0,1,2,3,4,5,7,8,9,10,12,14,17,18,19,20,22,23,24,25,27,28]
      let supplied := positions.map (fun i => gd[i]!) ++ #[phaseArgs[24]!,selfData]
      let levels := g.getAppFn.constLevels!
      let mut t := generic.type.instantiateLevelParams generic.levelParams levels
      for a in supplied do
        unless t.isForall do throwError "Expected unchanged literal model argument"
        t := t.bindingBody!.instantiate1 a
      let value := mkAppN (mkConst generic.name levels) supplied
      return (← mkLambdaFVars all value,← mkForallFVars all t)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual original interior model is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams:=original.levelParams,type,value})

derive_actual_original_interior_model positive_original_interior_model_from_actual_reference_index
end IndexTheory.Index.SWOriginalInteriorModel4
#lint- only unusedArguments simpNF synTaut
