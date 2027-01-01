import IndexTheory.Index.PhaseIrreducibleManifold
import IndexTheory.Index.SWFixedModelData4
import IndexTheory.Index.SWPhaseCurvatureIndex4
import IndexTheory.Index.SWReducibleExcisionGraph4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.SWIrreducibleManifold4

/- Substitute the literal actual equation/carrier dictionaries, genuine
constant reference index and exact physical action into the proved generic
manifold construction. Regularity of the curvature value is retained until the
common Sard consumer discharges it. -/
open Lean Meta Elab Command in
elab "specialize_actual_irreducible_manifolds " target:ident : command => do
  liftTermElabM do
    let old ← getConstInfo ``SWFixedModelData4.positive_fixed_model_data_of_hodge_inverse
    let phaseInfo ← getConstInfo ``SWPhaseCurvatureIndex4.positive_phase_curvature_indices_of_hodge_inverse
    let graph ← getConstInfo ``SWReducibleExcisionGraph4.positive_reducible_excision_graph_of_hodge_inverse
    let generic ← getConstInfo ``PhaseIrreducibleManifold.regular_irreducible_manifold
    let some body := old.value? true | throwError "Expected original fixed-model Data proof"
    let some phaseBody := phaseInfo.value? true | throwError "Expected original phase invariance data"
    let some graphBody := graph.value? true | throwError "Expected actual complete carriers"
    let count ← lambdaTelescope graphBody fun xs _ => pure xs.size
    let (value,type) ← lambdaTelescope body fun all package => do
      unless package.isAppOfArity ``And.intro 4 && all.size==count+4 do
        throwError "Expected two actual maps and unchanged geometry/T3 prefix"
      let mut g := graphBody
      for a in all[:count] do
        unless g.isLambda do throwError "Expected original complete geometry binder"
        g := g.bindingBody!.instantiate1 a
      let gd := g.getAppArgs
      unless gd.size==31 do throwError "Expected actual graph dictionaries"
      let mut ph := phaseBody
      for a in all do
        unless ph.isLambda do throwError "Expected unchanged phase geometry binders"
        ph := ph.bindingBody!.instantiate1 a
      unless ph.isAppOfArity ``And.intro 4 do throwError "Expected both actual phase packages"
      let pp := package.getAppArgs
      let qq := ph.getAppArgs
      let applyOne := fun (stored phaseStored : Expr) => do
        let d := stored.getAppArgs
        let p := phaseStored.getAppArgs
        unless d.size==26 && p.size==23 do throwError "Expected genuine Data and phase prefixes"
        let supplied := d ++ #[gd[26]!,p[21]!]
        let levels := stored.getAppFn.constLevels!
        let mut t := generic.type.instantiateLevelParams generic.levelParams levels
        for a in supplied do
          unless t.isForall do throwError "Expected exact original manifold prefix"
          t := t.bindingBody!.instantiate1 a
        return (mkAppN (mkConst generic.name levels) supplied,t)
      let (v1,t1) ← applyOne pp[2]! qq[2]!
      let (v2,t2) ← applyOne pp[3]! qq[3]!
      return (← mkLambdaFVars all (mkAppN (mkConst ``And.intro) #[t1,t2,v1,v2]),
        ← mkForallFVars all (mkAppN (mkConst ``And) #[t1,t2]))
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual irreducible manifold theorem is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := old.levelParams,type,value})

specialize_actual_irreducible_manifolds positive_irreducible_manifolds_of_hodge_inverse
end IndexTheory.Index.SWIrreducibleManifold4
#lint- only unusedArguments simpNF synTaut
