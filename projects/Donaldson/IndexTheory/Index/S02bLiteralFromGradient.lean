import IndexTheory.Index.LiteralSWInputsSplitNear
import IndexTheory.Index.S02bFromGradient
import Mathlib.Tactic.Linter

/-!
# The literal S02 split into Gårding and injectivity; injectivity from H1 gradient closure

`LiteralSWInputsSplitNear.literalS02Near (geometry)` is `Garding L J ∧ InjectiveCLM L` for the
literal Coulomb d⁺ `L` on Codex's `K4` and the compact inclusion `J`. This file generates:
- `literalS02a (geometry)`, the Gårding conjunct;
- `literalS02b (geometry)`, the injectivity conjunct;
- `literalS02Near_of_parts (geometry) : literalS02a → literalS02b → literalS02Near`;
- `literalS02b_of_gradient (geometry) : S02bFromGradient.H1GradientClosure … → literalS02b`.

The two predicates are read off the value of `literalS02Near`, so they are syntactically its
conjuncts. `literalS02b_of_gradient` applies `injectiveCLM_of_eq_zero` to the literal `L` and to
`S02bFromGradient.original_K4_eq_zero_of_dPlus`. The kernel checks that the literal `L` is Codex's
`original_K4_dPlus`: both are the completed d⁺ composed with `realToImaginaryH4.symm` on `K4`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.S02bLiteralFromGradient

/-- A bounded operator whose kernel is zero is injective, in the form `InjectiveCLM`. -/
theorem injectiveCLM_of_eq_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) (h : ∀ x, L x = 0 → x = 0) :
    CoulombGardingBound.InjectiveCLM L :=
  (injective_iff_map_eq_zero L).mpr h

open Lean Meta Elab Command

/-- Apply constant `c` to arguments chosen by binder name (`m`), synthesized instances, and then
`extra` in order, stopping once `extra` is used up. Universe levels are fixed by unifying the
sorts of type binders. -/
private def applyByNames (c : Name) (m : Name → Option Expr) (extra : Array Expr) :
    MetaM Expr := do
  let info ← getConstInfo c
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut e := mkConst c lvls
  let mut ty := info.type.instantiateLevelParams info.levelParams lvls
  let mut k := 0
  while ty.isForall do
    let .forallE nm d b bi := ty | throwError "unreachable"
    if bi.isInstImplicit then
      let v ← synthInstance (← instantiateMVars d)
      e := mkApp e v
      ty := b.instantiate1 v
    else
      match m nm with
      | some v =>
          if d.isSort then
            unless ← isDefEq d (← inferType v) do throwError "Universe mismatch at {nm}"
          e := mkApp e v
          ty := b.instantiate1 v
      | none =>
          if k < extra.size then
            e := mkApp e extra[k]!
            ty := b.instantiate1 extra[k]!
            k := k + 1
          else
            break
  unless k == extra.size do throwError "Unused arguments for {c}"
  instantiateMVars e

/-- Generate `literalS02a`, `literalS02b`, `literalS02Near_of_parts` and
`literalS02b_of_gradient`. -/
elab "define_literal_s02_parts" : command => liftTermElabM do
  let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
  let pInfo ← getConstInfo ``LiteralSWInputsSplitNear.literalS02Near
  let ns ← getCurrNamespace
  let nA := ns ++ `literalS02a
  let nB := ns ++ `literalS02b
  let nParts := ns ++ `literalS02Near_of_parts
  let nGrad := ns ++ `literalS02b_of_gradient
  let levels := info.levelParams.map Level.param
  unless pInfo.levelParams == info.levelParams do throwError "Unexpected universe parameters"
  let decls ← forallTelescope info.type fun xs _ => do
    let n := xs.size
    let conn := xs[n-8]!
    let params := (xs.extract 0 (n-7)).filter (· != conn)
    let body := (pInfo.value!.instantiateLevelParams pInfo.levelParams levels).beta params
    unless body.isAppOfArity ``And 2 do throwError "Expected `Garding L J ∧ InjectiveCLM L`"
    let gard := body.getAppArgs[0]!
    let inj := body.getAppArgs[1]!
    unless inj.isAppOfArity ``CoulombGardingBound.InjectiveCLM 7 do
      throwError "Expected `InjectiveCLM L`"
    let vA ← mkLambdaFVars params gard
    let vB ← mkLambdaFVars params inj
    let ty ← mkForallFVars params (mkSort Level.zero)
    let aA := mkAppN (mkConst nA levels) params
    let aB := mkAppN (mkConst nB levels) params
    let whole := mkAppN (mkConst pInfo.name levels) params
    let parts ← withLocalDeclD `hA aA fun hA => withLocalDeclD `hB aB fun hB => do
      let prf := mkAppN (mkConst ``And.intro) #[gard, inj, hA, hB]
      return (← mkForallFVars (params ++ #[hA, hB]) whole,
        ← mkLambdaFVars (params ++ #[hA, hB]) prf)
    let mut names : Std.HashMap Name Expr := {}
    for x in params do
      names := names.insert (← x.fvarId!.getUserName) x
    let same : Name → Option Expr := fun nm => names[nm]?
    let hgT ← applyByNames ``S02bFromGradient.H1GradientClosure same #[]
    let grad ← withLocalDeclD `hgrad hgT fun hg => do
      let kform ← applyByNames ``S02bFromGradient.original_K4_eq_zero_of_dPlus same #[hg]
      let prf := mkAppN (mkConst ``injectiveCLM_of_eq_zero inj.getAppFn.constLevels!)
        (inj.getAppArgs.push kform)
      return (← mkForallFVars (params ++ #[hg]) aB, ← mkLambdaFVars (params ++ #[hg]) prf)
    return (vA, vB, ty, parts, grad)
  let (vA, vB, ty, (partsType, partsValue), (gradType, gradValue)) := decls
  for e in [vA, vB, ty, partsType, partsValue, gradType, gradValue] do
    if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
  let dA : DefinitionVal := {name := nA, levelParams := info.levelParams, type := ty, value := vA, hints := .regular 0, safety := .safe}
  addDecl (.defnDecl dA)
  let dB : DefinitionVal := {name := nB, levelParams := info.levelParams, type := ty, value := vB, hints := .regular 0, safety := .safe}
  addDecl (.defnDecl dB)
  addDecl (.thmDecl {name := nParts, levelParams := info.levelParams, type := partsType, value := partsValue})
  addDecl (.thmDecl {name := nGrad, levelParams := info.levelParams, type := gradType, value := gradValue})

/- `literalS02a`, `literalS02b`, `literalS02Near_of_parts` and `literalS02b_of_gradient`. -/
define_literal_s02_parts

end IndexTheory.Index.S02bLiteralFromGradient
#lint- only unusedArguments simpNF synTaut
