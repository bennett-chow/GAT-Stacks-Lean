import IndexTheory.Index.PhaseSelfKernelDimension
import IndexTheory.Index.SWPhaseKernelFixedModel4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.SWSelfPhaseDimension4

/- Specialize the proved self-phase extraction to BOTH genuine original
curvature maps, retaining the named reference H1 Dirac index already derived
by the accepted H4 Fredholm comparison. No new index value is supplied. -/
open Lean Meta Elab Command in
elab "specialize_actual_self_phase_dimensions " target:ident : command => do
  liftTermElabM do
    let old ← getConstInfo ``SWPhaseKernelFixedModel4.positive_phase_fixed_models_of_hodge_inverse
    let generic ← getConstInfo ``PhaseSelfKernelDimension.self_phase_kernel_dimensions
    let some body := old.value? true | throwError "Expected actual fixed-phase-model proof"
    let (value,type) ← lambdaTelescope body fun geometry package => do
      unless package.isAppOfArity ``And.intro 4 do throwError "Expected BOTH original curvature maps"
      let pp := package.getAppArgs
      let applyOne := fun (stored : Expr) => do
        let d := stored.getAppArgs
        unless d.size==26 do throwError "Expected exact original geometry and named reference index"
        let levels := stored.getAppFn.constLevels!
        let mut t := generic.type.instantiateLevelParams generic.levelParams levels
        for a in d do
          unless t.isForall do throwError "Expected unchanged original self-phase argument"
          t := t.bindingBody!.instantiate1 a
        return (mkAppN (mkConst generic.name levels) d,t)
      let (v1,t1) ← applyOne pp[2]!
      let (v2,t2) ← applyOne pp[3]!
      let value := mkAppN (mkConst ``And.intro) #[t1,t2,v1,v2]
      let type := mkAppN (mkConst ``And) #[t1,t2]
      return (← mkLambdaFVars geometry value,← mkForallFVars geometry type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual self-phase dimensions are not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams:=old.levelParams,type,value})

specialize_actual_self_phase_dimensions positive_self_phase_kernel_dimensions_of_hodge_inverse
end IndexTheory.Index.SWSelfPhaseDimension4
#lint- only unusedArguments simpNF synTaut
