import IndexTheory.Index.LiteralS06FieldGlue
import Mathlib.Tactic.Linter

/-!
# S06 at the zero background from Air's kernel field, guarded by the Coulomb inverse

`LiteralSWInputsSplitZero.literalS06Zero (geometry)` is `∀ T3 hr hl, horient`, where `T3` is a
Coulomb inverse with its two inverse laws `hr`, `hl`. The field input
`LiteralS06FieldGlue.literalS06FieldZero (geometry)` (`∀ η, KernelOrientationNear G₀ f1₀ 0 η`)
does not mention `T3`. This file generates the version guarded by the same telescope, which asks
for no more than the target needs (Codex's producer
`ActualConstructedJoinedRegularConsumer.actual_constructed_regular_orientation` takes `T3 hr hl`
as premises):
- `literalS06FieldZeroT3 (geometry) : Prop := ∀ T3 hr hl, ∀ η, KernelOrientationNear G₀ f1₀ 0 η`,
  with `T3 hr hl` exactly the binders of the telescope of `literalS06Zero`;
- `literalS06Zero_of_fieldT3 (geometry) : literalS06FieldZeroT3 (geometry) →
  literalS06Zero (geometry)`: the glue `S06GlueAssembly.orientableAtlasNear_of_kernelField`
  applied under the telescope;
- `literalS06FieldZeroT3_of_field (geometry) : literalS06FieldZero (geometry) →
  literalS06FieldZeroT3 (geometry)`: the trivial weakening.

The literal data are read off exactly as in `LiteralS06FieldGlue`: from the value of
`ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse`, with the zero background
synthesized as in `LiteralSWInputsSplitZero`. Before `addDecl`, the glue binder types, the glue
conclusion, the field body (against the unfolded `literalS06FieldZero`) and the three binders
`T3 hr hl` (names and types, against the unfolded `literalS06Zero`) are checked with `isDefEq`
at instances transparency. No literal term is reduced or printed.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.LiteralS06FieldGlueT3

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

/-- Generate `literalS06FieldZeroT3`, `literalS06Zero_of_fieldT3` and
`literalS06FieldZeroT3_of_field`. -/
elab "define_literal_s06_field_t3" : command => liftTermElabM do
  let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
  let s6 ← getConstInfo ``LiteralSWInputsSplitZero.literalS06Zero
  let fld ← getConstInfo ``LiteralS06FieldGlue.literalS06FieldZero
  let shape ← getConstInfo ``LiteralShapeNonpositivityNear.index_nonpos_of_literal_shapes
  let glue ← getConstInfo ``S06GlueAssembly.orientableAtlasNear_of_kernelField
  unless shape.levelParams.isEmpty && glue.levelParams.isEmpty do
    throwError "Unexpected universe parameters of the generic statements"
  unless s6.levelParams == info.levelParams && fld.levelParams == info.levelParams do
    throwError "Unexpected universe parameters of the literal statements"
  let levels := info.levelParams.map Level.param
  let ns ← getCurrNamespace
  let nField := ns ++ `literalS06FieldZeroT3
  let nThm := ns ++ `literalS06Zero_of_fieldT3
  let nWeak := ns ++ `literalS06FieldZeroT3_of_field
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
    -- The zero background, synthesized as in `LiteralSWInputsSplitZero`.
    let zB ← mkZeroOf (← inferType β)
    let zU ← mkZeroOf (← inferType u)
    let s6At := mkAppN (mkConst s6.name levels) params
    let fldAt := mkAppN (mkConst fld.name levels) params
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
      checkDefEq s!"Glue binder type mismatch at {j}" glueDoms[j]! shapeDoms[gIdx[j]!]!
    let .forallE _ fieldTy concl _ := glueRest | throwError "Expected the kernel-field premise"
    if concl.hasLooseBVars then throwError "Glue conclusion depends on the kernel field"
    checkDefEq "Glue conclusion mismatch" concl horient
    if (fieldTy.abstract #[t3, hr, hl]).hasLooseBVars then
      throwError "Kernel field depends on the Coulomb inverse"
    -- The unguarded field, unfolded.
    let fldBody := (fld.value!.instantiateLevelParams fld.levelParams levels).beta params
    checkDefEq "literalS06FieldZero mismatch" (sub fieldTy) fldBody
    -- The target, unfolded, and its `T3 hr hl` binders.
    let expected := (s6.value!.instantiateLevelParams s6.levelParams levels).beta params
    checkDefEq "literalS06Zero mismatch" (sub (← mkForallFVars #[t3, hr, hl] concl)) expected
    let guarded := sub (← mkForallFVars #[t3, hr, hl] fieldTy)
    let (gNames, gDoms, gRest) ← peelBinders guarded #[t3, hr, hl]
    let (eNames, eDoms, _) ← peelBinders expected #[t3, hr, hl]
    for j in [:3] do
      unless gNames[j]! == eNames[j]! do throwError "Coulomb inverse binder name mismatch"
      checkDefEq s!"Coulomb inverse binder type mismatch at {j}" gDoms[j]! eDoms[j]!
    checkDefEq "Guarded field body mismatch" gRest fldBody
    -- Declarations.
    let fieldValue ← mkLambdaFVars params guarded
    let fieldType ← mkForallFVars params (mkSort Level.zero)
    let fieldAt := mkAppN (mkConst nField levels) params
    let glueAt := mkAppN (mkConst glue.name) gArgs
    let thm ← withLocalDeclD `h fieldAt fun h => do
      let prf ← mkLambdaFVars #[t3, hr, hl] (mkApp glueAt (mkAppN h #[t3, hr, hl]))
      return (← mkForallFVars (params.push h) s6At, ← mkLambdaFVars (params.push h) (sub prf))
    let weak ← withLocalDeclD `h fldAt fun h => do
      let prf ← mkLambdaFVars #[t3, hr, hl] h
      return (← mkForallFVars (params.push h) fieldAt, ← mkLambdaFVars (params.push h) (sub prf))
    return (fieldType, fieldValue, thm, weak)
  let (fieldType, fieldValue, (thmType, thmValue), (weakType, weakValue)) := decls
  for e in [fieldType, fieldValue, thmType, thmValue, weakType, weakValue] do
    if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
  let dField : DefinitionVal := {name := nField, levelParams := info.levelParams, type := fieldType, value := fieldValue, hints := .regular 0, safety := .safe}
  addDecl (.defnDecl dField)
  let dThm : TheoremVal := {name := nThm, levelParams := info.levelParams, type := thmType, value := thmValue}
  addDecl (.thmDecl dThm)
  let dWeak : TheoremVal := {name := nWeak, levelParams := info.levelParams, type := weakType, value := weakValue}
  addDecl (.thmDecl dWeak)

/- `literalS06FieldZeroT3`, `literalS06Zero_of_fieldT3` and `literalS06FieldZeroT3_of_field`. -/
define_literal_s06_field_t3

end IndexTheory.Index.LiteralS06FieldGlueT3
#lint- only unusedArguments simpNF synTaut
