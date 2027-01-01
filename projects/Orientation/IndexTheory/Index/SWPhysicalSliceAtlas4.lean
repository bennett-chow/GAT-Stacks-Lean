import IndexTheory.Index.PhysicalSliceQuotientAtlas
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWPhysicalSliceAtlas4
private theorem swap_level_invariance {X : Type*} (G N : X → Prop)
    (A : Circle → X → X)
    (h : ∀ z x, (G (A z x) ∧ N (A z x)) ↔ (G x ∧ N x)) :
    ∀ z x, A z x ∈ {x | N x ∧ G x} ↔ x ∈ {x | N x ∧ G x} := by
  intro z x
  simpa only [Set.mem_ofPred_eq, and_comm] using h z x

/- These declarations are ordinary closed theorems checked by Lean's kernel.
The stored actual quotient producer supplies every geometric parameter, norm,
physical shift action, invariant nonzero level and continuity proof literally. -/
open Lean Meta Elab Command in
elab "specialize_actual_slice_atlas " target:ident " using " helper:ident : command => do
  liftTermElabM do
    let old ← getConstInfo ``UniversalCircleQuotient4.positive_quotient_topology
    let some body := old.value? | throwError "Expected original geometric quotient proof"
    let generic ← getConstInfo helper.getId
    let (value,type) ← lambdaTelescope body fun geometry package => do
      let data := package.getAppArgs
      unless data.size==11 do throwError "Expected original eleven-argument level topology"
      let ty ← whnf (← inferType package)
      unless ty.isAppOfArity ``And 2 do throwError "Expected actual quotient topology conjunction"
      let hv := mkAppN (mkConst ``And.left) #[ty.getAppArgs[0]!,ty.getAppArgs[1]!,package]
      let rest := mkAppN (mkConst ``And.right) #[ty.getAppArgs[0]!,ty.getAppArgs[1]!,package]
      let rt ← whnf (← inferType rest)
      let hc := mkAppN (mkConst ``And.left) #[rt.getAppArgs[0]!,rt.getAppArgs[1]!,rest]
      let A := data[4]!
      unless A.isAppOfArity ``UniversalCircle4.shiftCircle 5 do
        throwError "Expected unchanged actual physical phase action"
      let d := A.getAppArgs
      let ux ← getDecLevel data[0]!
      let act := mkAppN (mkConst ``UniversalCircleQuotient4.levelAction [ux])
        (#[data[0]!] ++ data.extract 2 8)
      let aty ← inferType act
      let X := aty.getAppArgs[1]!
      unless X.isAppOfArity ``Subtype 2 do throwError "Expected literal nonzero named-Dirac level"
      let S := X.getAppArgs[1]!
      let ng := data[1]!.getAppArgs
      let up ← getDecLevel d[0]!
      let ue ← getDecLevel d[1]!
      let hS := mkAppN (mkConst ``swap_level_invariance [ux])
        #[data[0]!,data[2]!,data[3]!,A,data[7]!]
      let mut args := #[d[0]!,d[1]!,ng[2]!,d[2]!,d[3]!,S,d[4]!,hS,act,hc,hv]
      if helper.getId == ``PhysicalSliceQuotientAtlas.slice_patches_cover then
        let hn ← withLocalDeclD `x X fun x => do
          let hx ← mkAppM ``Subtype.property #[x]
          let hty ← whnf (← inferType hx)
          unless hty.isAppOfArity ``And 2 do throwError "Expected original nonzero-first conjunction"
          let hn := mkAppN (mkConst ``And.left) #[hty.getAppArgs[0]!,hty.getAppArgs[1]!,hx]
          mkLambdaFVars #[x] hn
        args := args.push hn
      let c := mkConst generic.name [up,ue]
      let mut remaining := generic.type.instantiateLevelParams generic.levelParams [up,ue]
      for a in args do
        unless remaining.isForall do throwError "Expected literal generic atlas binder"
        remaining := remaining.bindingBody!.instantiate1 a
      return (← mkLambdaFVars geometry (mkAppN c args), ← mkForallFVars geometry remaining)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual atlas specialization is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl { name, levelParams := old.levelParams, type, value })

/- All bounded-functional positive phase slices embed openly into the genuine
original nonzero named-Dirac quotient, with exact representatives and image. -/
specialize_actual_slice_atlas positive_actual_slice_patches using IndexTheory.Index.PhysicalSliceQuotientAtlas.actual_slice_open_embedding
/- These actual slice patches cover the whole nonzero named-Dirac quotient.
No Hodge inverse, compactness, finite-dimensionality or nonlinear bound is assumed. -/
specialize_actual_slice_atlas positive_actual_slice_patches_cover using IndexTheory.Index.PhysicalSliceQuotientAtlas.slice_patches_cover
end IndexTheory.Index.SWPhysicalSliceAtlas4
#lint- only unusedArguments simpNF synTaut
