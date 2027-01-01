import IndexTheory.Index.AirS06Bridge
import IndexTheory.FredholmOrientation.LiteralSWNeighborhood4
import Mathlib.Tactic.Linter

/-! Literal original-operator fields in Pro's exact predicate namespace.
Named propositions retain the original geometry and inverse telescope. The
adapter changes only the definitionally identical terminal field predicate.
Every declaration is checked by the kernel; no extra premise is supplied. -/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.ProLiteralInterfaceBridge
open Lean Meta Elab Command

private def retainedPackage (e : Expr) : MetaM Expr := do
  match e with
  | .proj ``Subtype 0 p => return p
  | _ =>
    unless e.isAppOf ``Subtype.val do throwError "Expected the original statement projection"
    return e.getAppArgs.back!

elab "define_literal_pro_s06_adapters" : command => liftTermElabM do
  let ns ← getCurrNamespace
  let fieldInfo ← getConstInfo ``LiteralSWNeighborhood4.Field
  let fieldLevels := fieldInfo.levelParams.map fun _ => Level.zero
  let fieldType := fieldInfo.type.instantiateLevelParams fieldInfo.levelParams fieldLevels
  let fieldValue ← forallTelescope fieldType fun xs _ => do
    let original := (fieldInfo.value!.instantiateLevelParams fieldInfo.levelParams fieldLevels).beta xs
    let package ← retainedPackage original
    let pi ← getConstInfo package.getAppFn.constName!
    let pair := (pi.value!.instantiateLevelParams pi.levelParams package.getAppFn.constLevels!).beta package.getAppArgs
    unless pair.isAppOfArity ``Subtype.mk 4 do throwError "Expected the retained original proposition/proof"
    let originalStatement := pair.getAppArgs[2]!
    let statement ← forallTelescope originalStatement fun guards terminal => do
      unless guards.size == 4 && terminal.isAppOf ``S06FieldInterface.KernelOrientationNear do
        throwError "Expected the four original guards and actual field predicate"
      -- Air places the complex structure last among the instances; Pro places
      -- it immediately before the real structure on E. Retain all 17 original
      -- arguments, permuting only this dictionary into Pro's declared order.
      let a := terminal.getAppArgs
      unless a.size == 17 do throwError "Unexpected original field argument telescope"
      let proArgs := (a.extract 0 7).push a[12]! ++ a.extract 7 12 ++ a.extract 13 17
      let proTerminal := mkAppN (mkConst ``Index.S06FieldInterface.KernelOrientationNear) proArgs
      mkForallFVars guards proTerminal
    mkLambdaFVars xs statement
  addDecl (.defnDecl {name := ns ++ `Field, levelParams := [], type := fieldType, value := fieldValue, hints := .regular 0, safety := .safe})
  let zeroInfo ← getConstInfo ``LiteralSWNeighborhood4.ZeroField
  let zeroLevels := zeroInfo.levelParams.map fun _ => Level.zero
  let zeroType := zeroInfo.type.instantiateLevelParams zeroInfo.levelParams zeroLevels
  let zeroValue ← forallTelescope zeroType fun xs _ => do
    let body := (zeroInfo.value!.instantiateLevelParams zeroInfo.levelParams zeroLevels).beta xs
    unless body.isAppOf ``LiteralSWNeighborhood4.Field do throwError "Expected the same zero specialization"
    mkLambdaFVars xs (mkAppN (mkConst (ns ++ `Field)) body.getAppArgs)
  addDecl (.defnDecl {name := ns ++ `ZeroField, levelParams := [], type := zeroType, value := zeroValue, hints := .regular 0, safety := .safe})
  for (source, target) in [
      (``LiteralSWNeighborhood4.positive_kernelOrientationNear_of_hodge_inverse, `positive_kernelOrientationNear_T3),
      (``LiteralSWNeighborhood4.positive_zero_kernelOrientationNear_of_hodge_inverse, `positive_zero_kernelOrientationNear_T3)] do
    let info ← getConstInfo source
    let levels := info.levelParams.map fun _ => Level.zero
    let targetType ← forallTelescope (info.type.instantiateLevelParams info.levelParams levels) fun xs body => do
      let fieldName ← if body.isAppOf ``LiteralSWNeighborhood4.Field then pure (ns ++ `Field)
        else if body.isAppOf ``LiteralSWNeighborhood4.ZeroField then pure (ns ++ `ZeroField)
        else throwError "Unexpected literal theorem target"
      mkForallFVars xs (mkAppN (mkConst fieldName) body.getAppArgs)
    let proof := mkConst source levels
    for e in [targetType, proof] do
      if e.hasMVar || e.hasFVar || e.hasLooseBVars then throwError "Literal adapter is not closed"
    -- The kernel checks the complete original theorem against the Pro predicate.
    addDecl (.thmDecl {name := ns ++ target, levelParams := [], type := targetType, value := proof})

define_literal_pro_s06_adapters

end IndexTheory.FredholmOrientation.ProLiteralInterfaceBridge
#lint- only unusedArguments simpNF checkType synTaut
