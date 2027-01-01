import IndexTheory.Index.PhaseFixedModelData
import IndexTheory.Index.SWPhaseKernelFixedModel4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.SWFixedModelData4

/- On each of the two original curvature maps, use the actual exported constant
Coulomb Dirac index family and the constructed regular Data. This directly
consumes the Euclidean domain, fiber homeomorphism and smooth compatibility
wrappers, with the genuine reference index and original max product norms. -/
open Lean Meta Elab Command in
elab "specialize_actual_fixed_model_data " target:ident : command => do
  liftTermElabM do
    let old ← getConstInfo ``SWPhaseKernelFixedModel4.positive_phase_fixed_models_of_hodge_inverse
    let generic ← getConstInfo ``PhaseFixedModelData.regular_phase_fixed_model_data
    let constant ← getConstInfo ``SWConstantDiracIndex4.positive_coulomb_dirac_fredholm_constant_index
    let some body := old.value? true | throwError "Expected actual original fixed-model theorem"
    let (value,type) ← lambdaTelescope body fun all package => do
      unless package.isAppOfArity ``And.intro 4 do throwError "Expected both original curvature maps"
      let bases ← all.filterM fun x => return (← x.fvarId!.getDecl).userName==`β
      unless bases.size==1 do throwError "Expected the unique original real-H4 base coefficient"
      let pp := package.getAppArgs
      let applyOne := fun (stored : Expr) => do
        let d := stored.getAppArgs
        unless d.size==26 do throwError "Expected actual original geometry and fixed reference index"
        let hc ← withLocalDeclD `p d[0]! fun p => do
          let op := (mkApp d[17]! p).headBeta
          unless op.getAppFn.constName?==some ``RoughH4CompletedOperator4.positiveH4Dirac do
            throwError "Expected literal named Coulomb H4 Dirac family"
          let opArgs := op.getAppArgs
          let family := mkAppN (mkConst constant.name op.getAppFn.constLevels!)
            (opArgs.set! (opArgs.size-1) bases[0]!)
          let atPoint := mkApp family p
          let tp ← whnf (← inferType atPoint)
          unless tp.isAppOfArity ``And 2 do throwError "Expected actual constant-index family"
          let indexProof := mkAppN (mkConst ``And.right) #[tp.getAppArgs[0]!,tp.getAppArgs[1]!,atPoint]
          mkLambdaFVars #[p] indexProof
        let supplied := d.set! 25 hc
        let levels := stored.getAppFn.constLevels!
        let mut t := generic.type.instantiateLevelParams generic.levelParams levels
        for a in supplied do
          unless t.isForall do throwError "Expected exact generic fixed-model Data prefix"
          t := t.bindingBody!.instantiate1 a
        return (mkAppN (mkConst generic.name levels) supplied,t)
      let (v1,t1) ← applyOne pp[2]!
      let (v2,t2) ← applyOne pp[3]!
      let value := mkAppN (mkConst ``And.intro) #[t1,t2,v1,v2]
      let type := mkAppN (mkConst ``And) #[t1,t2]
      return (← mkLambdaFVars all value,← mkForallFVars all type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual fixed-model Data construction is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := old.levelParams,type,value})

specialize_actual_fixed_model_data positive_fixed_model_data_of_hodge_inverse
end IndexTheory.Index.SWFixedModelData4
#lint- only unusedArguments simpNF synTaut
