import IndexTheory.Index.S06FieldInputs
import IndexTheory.Index.LiteralSWInputsSplitZero
import Mathlib.Tactic.Linter

/-!
# S06 at the zero background from Air's kernel field

`LiteralSWInputsSplitZero.literalS06Zero (geometry)` is, for every Coulomb inverse `T3` (with its
two inverse laws `hr`, `hl`), the `horient` premise of
`LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes` for the unperturbed literal SW maps
(background `β = 0`, base spinor `u = 0`):
`∀ η hs w, OrientableAtlasNear (u := 0) (physicalAction G f1 0 η hs) (continuity) k w`.
The glue theorem `S06GlueAssembly.orientableAtlasNear_of_kernelField` concludes exactly this
from Air's interface `∀ η, KernelOrientationNear G f1 u η`.

This file generates, for every literal geometry (the parameters of `literalS06Zero`):
- `literalS06FieldZero (geometry) : Prop`: `∀ η, KernelOrientationNear G₀ f1₀ 0 η` for the
  literal maps `G₀`, `f1₀` at `β = 0`, `u = 0`. It does not depend on the Coulomb inverse.
- `literalS06Zero_of_field (geometry) : literalS06FieldZero (geometry) → literalS06Zero (geometry)`.
  For every `T3 hr hl` (vacuous here) this is `orientableAtlasNear_of_kernelField` applied to
  the literal `G, f1, D, L, B, c, u, hG, hf1, hg, hinv, k`.
- `literalS06Zero_of_generic (geometry) : S06FieldInputs.GenericKernelFieldInput →
  literalS06Zero (geometry)`. The generic input is instantiated at the literal data (with the
  literal completeness instances, symmetry of `B` and the Coulomb inverse `T3 hr hl`).

All literal data are read off the value of
`ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse`: it is the application
of `index_nonpos_of_literal_shapes` to the literal carriers, instances, maps and proofs, under
the `T3 hr hl` telescope. The zero background `β = 0`, `u = 0` is synthesized exactly as in
`LiteralSWInputsSplitZero` (`Zero.zero` with the synthesized instance). Before `addDecl`, every binder type of the glue theorem and of the generic
input is checked (`isDefEq` at instances transparency) against the binder type of
`index_nonpos_of_literal_shapes` that the literal argument already inhabits, and the glue
conclusion is checked against the `horient` premise and against the unfolded `literalS06Zero`.
No literal term is reduced or printed.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.LiteralS06FieldGlue

open Lean Meta Elab Command

/-- Instantiate the leading binders of `ty` with `vals`, without reduction. Returns the binder
names, the binder domains (instantiated with the earlier arguments) and the remaining type. -/
private def peelBinders (ty : Expr) (vals : Array Expr) :
    MetaM (Array Name × Array Expr × Expr) := do
  let mut ty := ty
  let mut names := #[]
  let mut doms := #[]
  for x in vals do
    let .forallE nm d b _ := ty | throwError "Expected a binder"
    names := names.push nm
    doms := doms.push d
    ty := b.instantiate1 x
  return (names, doms, ty)

/-- `0 : T`, with the `Zero` instance synthesized (as in `LiteralSWInputsSplitZero`). -/
private def mkZeroOf (T : Expr) : MetaM Expr := do
  let lvl ← getDecLevel T
  let inst ← synthInstance (mkApp (mkConst ``Zero [lvl]) T)
  return mkAppN (mkConst ``Zero.zero [lvl]) #[T, inst]

/-- `isDefEq` at instances transparency; fails with `msg`. -/
private def checkDefEq (msg : String) (a b : Expr) : MetaM Unit := do
  unless ← withTransparency .instances (isDefEq a b) do throwError msg

/-- Generate `literalS06FieldZero`, `literalS06Zero_of_field` and `literalS06Zero_of_generic`. -/
elab "define_literal_s06_field" : command => liftTermElabM do
  let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
  let s6 ← getConstInfo ``LiteralSWInputsSplitZero.literalS06Zero
  let shape ← getConstInfo ``LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes
  let glue ← getConstInfo ``S06GlueAssembly.orientableAtlasNear_of_kernelField
  let gen ← getConstInfo ``S06FieldInputs.GenericKernelFieldInput
  unless shape.levelParams.isEmpty && glue.levelParams.isEmpty && gen.levelParams.isEmpty do
    throwError "Unexpected universe parameters of the generic statements"
  unless s6.levelParams == info.levelParams do
    throwError "Unexpected universe parameters of the literal statements"
  let levels := info.levelParams.map Level.param
  let ns ← getCurrNamespace
  let nField := ns ++ `literalS06FieldZero
  let nThm := ns ++ `literalS06Zero_of_field
  let nGen := ns ++ `literalS06Zero_of_generic
  let decls ← forallTelescope info.type fun xs _ => do
    let n := xs.size
    unless n ≥ 9 do throwError "Unexpected literal theorem shape"
    let conn := xs[n-8]!
    let β := xs[n-7]!
    let u := xs[n-6]!
    let t3 := xs[n-5]!
    let hr := xs[n-4]!
    let hl := xs[n-3]!
    let horient ← inferType xs[n-1]!
    let params := (xs.extract 0 (n-7)).filter (· != conn)
    -- The zero background, synthesized as in `LiteralSWInputsSplitZero` (the value of the
    -- imported theorem `literalS03S06Near_of_zero` is not available).
    let zB ← mkZeroOf (← inferType β)
    let zU ← mkZeroOf (← inferType u)
    let s6At := mkAppN (mkConst s6.name levels) params
    let sub := fun e : Expr => e.replaceFVars #[β, u] #[zB, zU]
    -- The literal application of `index_nonpos_of_literal_shapes` (39 arguments, through `hman`).
    let body := (info.value!.instantiateLevelParams info.levelParams levels).beta
      (xs.extract 0 (n-2))
    unless body.isAppOfArity shape.name 39 do
      throwError "Expected the literal application of `index_nonpos_of_literal_shapes`"
    let a := body.getAppArgs
    unless a[32]! == t3 && a[33]! == hr && a[34]! == hl do
      throwError "Expected the Coulomb inverse telescope"
    let (shapeNames, shapeDoms, shapeRest) ← peelBinders shape.type a
    let .forallE _ _ rest1 _ := shapeRest | throwError "Expected the compactness premise"
    let .forallE _ horient' _ _ := rest1 | throwError "Expected the orientation premise"
    if horient'.hasLooseBVars then throwError "Orientation premise depends on compactness"
    checkDefEq "Orientation premise mismatch" horient' horient
    -- Arguments of the glue theorem: the instances without the three `CompleteSpace`s, then
    -- `G f1 D L B c u hG hf1 hg hinv k`.
    let insts := (Array.range 19).filter fun i => !(shapeDoms[i]!.isAppOf ``CompleteSpace)
    unless insts.size == 16 do throwError "Expected three completeness instances"
    let gIdx := insts ++ #[19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 35]
    let gArgs := gIdx.map (a[·]!)
    let (glueNames, glueDoms, glueRest) ← peelBinders glue.type gArgs
    for j in [:gIdx.size] do
      if j ≥ 16 && glueNames[j]! != shapeNames[gIdx[j]!]! then
        throwError "Glue binder name mismatch at {glueNames[j]!}"
      checkDefEq s!"Glue binder type mismatch at {glueNames[j]!}" glueDoms[j]! shapeDoms[gIdx[j]!]!
    let .forallE _ fieldTy concl _ := glueRest | throwError "Expected the kernel-field premise"
    if concl.hasLooseBVars then throwError "Glue conclusion depends on the kernel field"
    checkDefEq "Glue conclusion mismatch" concl horient
    if (fieldTy.abstract #[t3, hr, hl]).hasLooseBVars then
      throwError "Kernel field depends on the Coulomb inverse"
    -- Arguments of the generic input: all instances, `G f1 D L B c u hG hf1 hg hB hinv T3 hr hl`.
    let nIdx := Array.range 19 ++ #[19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]
    let nArgs := nIdx.map (a[·]!)
    let (_, genDoms, genRest) ← peelBinders gen.value! nArgs
    for j in [:nIdx.size] do
      checkDefEq s!"Generic binder type mismatch at {j}" genDoms[j]! shapeDoms[nIdx[j]!]!
    checkDefEq "Generic field mismatch" genRest fieldTy
    -- The target, unfolded.
    let expected := (s6.value!.instantiateLevelParams s6.levelParams levels).beta params
    checkDefEq "literalS06Zero mismatch" (sub (← mkForallFVars #[t3, hr, hl] concl)) expected
    -- Declarations.
    let fieldValue ← mkLambdaFVars params (sub fieldTy)
    let fieldType ← mkForallFVars params (mkSort Level.zero)
    let fieldAt := mkAppN (mkConst nField levels) params
    let glueAt := mkAppN (mkConst glue.name) gArgs
    let thm ← withLocalDeclD `h fieldAt fun h => do
      let prf ← mkLambdaFVars #[t3, hr, hl] (mkApp glueAt h)
      return (← mkForallFVars (params.push h) s6At, ← mkLambdaFVars (params.push h) (sub prf))
    let thmGen ← withLocalDeclD `hgen (mkConst gen.name) fun hgen => do
      let prf ← mkLambdaFVars #[t3, hr, hl] (mkApp glueAt (mkAppN hgen nArgs))
      return (← mkForallFVars (params.push hgen) s6At,
        ← mkLambdaFVars (params.push hgen) (sub prf))
    return (fieldType, fieldValue, thm, thmGen)
  let (fieldType, fieldValue, (thmType, thmValue), (genType, genValue)) := decls
  for e in [fieldType, fieldValue, thmType, thmValue, genType, genValue] do
    if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
  let dField : DefinitionVal := {name := nField, levelParams := info.levelParams, type := fieldType, value := fieldValue, hints := .regular 0, safety := .safe}
  addDecl (.defnDecl dField)
  let dThm : TheoremVal := {name := nThm, levelParams := info.levelParams, type := thmType, value := thmValue}
  addDecl (.thmDecl dThm)
  let dGen : TheoremVal := {name := nGen, levelParams := info.levelParams, type := genType, value := genValue}
  addDecl (.thmDecl dGen)

/- `literalS06FieldZero`, `literalS06Zero_of_field` and `literalS06Zero_of_generic`. -/
define_literal_s06_field

end IndexTheory.Index.LiteralS06FieldGlue
#lint- only unusedArguments simpNF synTaut
