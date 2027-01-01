import IndexTheory.Index.UniversalPositiveIndex4
import Mathlib.Tactic.Linter
import Lean.Util.FoldConsts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.SWConstantDiracIndex4

/- Export the actual family proof already constructed from the accepted named
H4-to-reference-H1 comparison. The surrounding positive-index/Sard application
is not used: its stored family proof is independent of positivity, regularity,
T3 and the chosen physical spinor. Its exact original real-H4 coefficient and
complex Dirac operators are preserved. Ordinary closed theorem declaration. -/
open Lean Meta Elab Command in
elab "export_actual_constant_dirac_index " target:ident : command => do
  liftTermElabM do
    let old ← getConstInfo ``UniversalPositiveIndex4.positive_index_regular_kernel
    let some body := old.value? | throwError "Expected actual original-Coulomb family producer"
    let value ← lambdaTelescope body fun geometry package => do
      let d := package.getAppArgs
      unless d.size==17 do throwError "Expected unchanged actual positive-selection producer"
      let family := d[14]!
      unless family.getUsedConstants.contains
          ``RoughH4NamedIndex4.positiveH4Dirac_fredholm_and_index do
        throwError "Expected genuine named-H4-to-reference-H1 index comparison"
      mkLambdaFVars geometry family (usedOnly := true)
    let type ← inferType value
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual constant-index family is not a closed theorem"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := old.levelParams,type,value})

export_actual_constant_dirac_index positive_coulomb_dirac_fredholm_constant_index
end IndexTheory.Index.SWConstantDiracIndex4
#lint- only unusedArguments simpNF synTaut
