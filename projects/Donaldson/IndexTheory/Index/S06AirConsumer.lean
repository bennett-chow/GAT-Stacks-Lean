import IndexTheory.Index.AirLiteralS06Bridge
import IndexTheory.Index.S06FieldHeadlineT3
import Mathlib.Tactic.Linter

/-! Pro-owned copy of Air's recipient probe `ProGuardedConsumer` (commit 89d33231,
`FredholmOrientation/project notes`). Changes:
the namespace (Pro's), the fully qualified source constant, and `_` for the seven lambda binders that
are used only implicitly (Air's version fails the unusedVariables linter under warnings-as-errors).
The verbatim probe is kept in the project notes.

Recipient-side integration probe for Pro commit 0e8cbcb3b.

This file is excluded from the Air production aggregate. It must be compiled
in Pro's consistent supplement mirror before claiming the named guarded
headline input or AllS06ZeroInput. Its only new proof is application of the
Air literal theorem to the original Pro target, followed by Pro's own glue.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.S06AirConsumer

open Lean Meta Elab Command

elab "check_and_apply_air_literal_field" : command => liftTermElabM do
  let target ← getConstInfo ``Index.LiteralS06FieldGlueT3.literalS06FieldZeroT3
  let source ← getConstInfo
    ``FredholmOrientation.ProLiteralInterfaceBridge.positive_zero_kernelOrientationNear_T3
  unless target.levelParams.isEmpty && source.levelParams.isEmpty do
    throwError "Expected Pro's Type-valued geometry interface"
  let (type, value) ← forallTelescope target.type fun xs _ => do
    let expected := mkAppN (mkConst target.name) xs
    let proof := mkAppN (mkConst source.name) xs
    return (← mkForallFVars xs expected, ← mkLambdaFVars xs proof)
  for e in [type, value] do
    if e.hasMVar || e.hasFVar || e.hasLooseBVars then
      throwError "The guarded literal adapter is not closed"
  -- The ordinary kernel check compares the complete original target and proof.
  -- Avoid a redundant elaborator-level conversion of the large literal DAG.
  addDecl (.thmDecl {name := (← getCurrNamespace) ++ `literalS06FieldZeroT3, levelParams := [], type := type, value := value})

check_and_apply_air_literal_field

/-- The exact all-geometries guarded input, with no additional premise. -/
theorem quotientOrientationFieldInputT3 :
    Index.S06FieldHeadlineT3.QuotientOrientationFieldInputT3 :=
  fun _ _ _ _ _ _ _ g _ C q hm hq _ _ ρ a b ha hb _ Qc _ _ σ a₀ b₀ ha₀ hb₀ =>
    literalS06FieldZeroT3 C g q hm hq ρ a b ha hb Qc σ a₀ b₀ ha₀ hb₀

/-- Pro's own atlas glue supplies its S06 headline input. -/
theorem allS06ZeroInput : Index.FiveInputsHeadline.AllS06ZeroInput :=
  Index.S06FieldHeadlineT3.allS06ZeroInput_of_quotientFieldT3 quotientOrientationFieldInputT3

end IndexTheory.Index.S06AirConsumer

#lint- only unusedArguments simpNF checkType synTaut
