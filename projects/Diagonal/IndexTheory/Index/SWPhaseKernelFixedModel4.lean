import IndexTheory.Index.PhaseKernelFixedModel
import IndexTheory.Index.SWRegularFiberCharts4
import IndexTheory.Index.SWConstantDiracIndex4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.SWPhaseKernelFixedModel4

/- Retain both genuine original curvature maps, all original geometry, and the
actual regular-point premises. The sole reference index is extracted from the
accepted named-H4-to-reference-H1 comparison at the literal Coulomb coefficient.
No fresh integer or numerical index formula is introduced. -/
open Lean Meta Elab Command in
elab "specialize_actual_fixed_phase_models " target:ident : command => do
  liftTermElabM do
    let old ← getConstInfo ``SWRegularFiberCharts4.positive_phase_regular_fiber_charts_of_hodge_inverse
    let generic ← getConstInfo ``PhaseKernelFixedModel.regular_phase_fiber_charts_with_fixed_models
    let named ← getConstInfo ``RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index
    let some body := old.value? true | throwError "Expected actual original regular-chart theorem"
    let (value,type) ← lambdaTelescope body fun all package => do
      unless package.isAppOfArity ``And.intro 4 do throwError "Expected two original curvature maps"
      let pp := package.getAppArgs
      let applyOne := fun (stored : Expr) => do
        let d := stored.getAppArgs
        unless d.size==24 do throwError "Expected exact accepted regular-chart geometry"
        let (k,hc) ← withLocalDeclD `p d[0]! fun p => do
          let op := (mkApp d[17]! p).headBeta
          unless op.getAppFn.constName?==some ``RoughH4CompletedOperator4.positiveH4Dirac do
            throwError "Expected the literal named H4 Dirac family, found {op.getAppFn}"
          let hidx := mkAppN (mkConst named.name op.getAppFn.constLevels!) op.getAppArgs
          let it ← whnf (← inferType hidx)
          unless it.isAppOfArity ``And 2 && it.getAppArgs[1]!.isAppOfArity ``And 2 do
            throwError "Expected genuine Fredholm, H1 and reference-index comparison"
          let tail := it.getAppArgs[1]!
          let tailProof := mkAppN (mkConst ``And.right) #[it.getAppArgs[0]!,tail,hidx]
          let eq := tail.getAppArgs[1]!
          unless eq.isAppOfArity ``Eq 3 do throwError "Expected reference index equality"
          let refProof := mkAppN (mkConst ``And.right) #[tail.getAppArgs[0]!,eq,tailProof]
          return (eq.getAppArgs[2]!,← mkLambdaFVars #[p] refProof)
        let supplied := d ++ #[k,hc]
        let levels := stored.getAppFn.constLevels!
        let mut t := generic.type.instantiateLevelParams generic.levelParams levels
        for a in supplied do
          unless t.isForall do throwError "Expected literal fixed-model geometry prefix"
          t := t.bindingBody!.instantiate1 a
        return (mkAppN (mkConst generic.name levels) supplied,t)
      let (v1,t1) ← applyOne pp[2]!
      let (v2,t2) ← applyOne pp[3]!
      let value := mkAppN (mkConst ``And.intro) #[t1,t2,v1,v2]
      let type := mkAppN (mkConst ``And) #[t1,t2]
      return (← mkLambdaFVars all value,← mkForallFVars all type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual fixed-model phase construction is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := old.levelParams,type,value})

specialize_actual_fixed_phase_models positive_phase_fixed_models_of_hodge_inverse
end IndexTheory.Index.SWPhaseKernelFixedModel4
#lint- only unusedArguments simpNF synTaut
