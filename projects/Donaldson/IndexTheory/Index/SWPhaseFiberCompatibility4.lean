import IndexTheory.Index.PhaseChartDataCompatibility
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.SWPhaseFiberCompatibility4

/- The same actual phase-splitting and curvature-index producers supply every
norm, equation, completed carrier and split derivative. Ordinary theorem terms
are submitted to the kernel; the resulting charts retain the local curvature
regularity premise until an actual regular parameter is consumed. -/
open Lean Meta Elab Command in
elab "specialize_actual_phase_compatibility " target:ident : command => do
  liftTermElabM do
    let old ← getConstInfo ``SWPhaseCurvatureIndex4.positive_phase_curvature_indices_of_hodge_inverse
    let graph ← getConstInfo ``SWReducibleExcisionGraph4.positive_reducible_excision_graph_of_hodge_inverse
    let generic ← getConstInfo ``PhaseChartDataCompatibility.regular_charts_with_compatible_changes
    let some body := old.value? | throwError "Expected actual phase-index abstraction"
    let some graphBody := graph.value? | throwError "Expected actual complete original carriers"
    let count ← lambdaTelescope graphBody fun xs _ => pure xs.size
    let (value,type) ← lambdaTelescope body fun all package => do
      unless package.isAppOfArity ``And.intro 4 do throwError "Expected two actual phase indices"
      unless all.size==count+4 do throwError "Expected original geometry, connectedness and three T3 binders"
      let mut g := graphBody
      for a in all[:count] do
        unless g.isLambda do throwError "Expected original complete-carrier geometry binder"
        g := g.bindingBody!.instantiate1 a
      let gd := g.getAppArgs
      unless gd.size==31 do throwError "Expected unchanged actual graph geometry package"
      let pp := package.getAppArgs
      let actual := mkAppN (mkConst old.name (old.levelParams.map Level.param)) all
      let actual1 := mkAppN (mkConst ``And.left) #[pp[0]!,pp[1]!,actual]
      let actual2 := mkAppN (mkConst ``And.right) #[pp[0]!,pp[1]!,actual]
      let applyOne := fun (stored actual : Expr) => do
        let d := stored.getAppArgs
        unless d.size==23 do throwError "Expected exact actual phase/smoothness/index data"
        let supplied := d.extract 0 19 ++ #[gd[6]!,gd[11]!,d[20]!,d[22]!,actual,gd[26]!,d[21]!]
        let levels := stored.getAppFn.constLevels!
        let mut t := generic.type.instantiateLevelParams generic.levelParams levels
        for a in supplied do
          unless t.isForall do throwError "Expected literal regular-fiber prefix"
          t := t.bindingBody!.instantiate1 a
        pure (mkAppN (mkConst generic.name levels) supplied,t)
      let (v1,t1) ← applyOne pp[2]! actual1
      let (v2,t2) ← applyOne pp[3]! actual2
      let value := mkAppN (mkConst ``And.intro) #[t1,t2,v1,v2]
      let type := mkAppN (mkConst ``And) #[t1,t2]
      return (← mkLambdaFVars all value,← mkForallFVars all type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual regular-fiber construction is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl { name, levelParams := old.levelParams, type, value })

specialize_actual_phase_compatibility positive_phase_compatible_fiber_charts_of_hodge_inverse
end IndexTheory.Index.SWPhaseFiberCompatibility4
#lint- only unusedArguments simpNF synTaut
