import IndexTheory.Index.S02bLiteralFromGradient
import Mathlib.Tactic.Linter

/-!
# Intake for S02a: the literal Gårding conjunct from the Gårding inequality of the named maps

`S02bLiteralFromGradient.literalS02a (geometry)` is `CoulombGardingBound.Garding L J` for the
operators `L` and `J` read off the literal SW statement:
- `L = D ∘L (e⁻¹ ∘L (K4 ↪ ·))`, where `D` is Codex's completed d⁺
  (`CompletedDPlus4.exists_unique_completed_dPlus … |>.choose_spec.2.choose`),
  `e = MetricCotangentImaginaryH4.realToImaginaryH4` and `K4 = ProCoulomb4.K4`;
- `J = compCLM (imaginaryToH3 …) (K4 ↪ ·)`.

This file generates, for every literal geometry (the 34 parameters of `literalS02a`):
- `literalS02a_of_named : Garding Lnamed Jnamed → literalS02a (geometry)`;
- `literalS02a_iff_named : literalS02a (geometry) ↔ Garding Lnamed Jnamed`;
- `namedS02a (geometry) : Prop := Garding Lnamed Jnamed`, the same hypothesis under a name, so
  that it can be stated in source without elaborating the carriers (stating
  `Garding (original_K4_dPlus …) (compCLM …)` directly in source times out in instance search
  for the normed structure of `ComplexH4`);

with Codex's named maps
- `Lnamed = OriginalK4CoordinateMaps4.original_K4_dPlus C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀`,
- `Jnamed = compCLM (MetricCotangentImaginaryH4.imaginaryToH3 Q σ a₀ b₀ ha₀ hb₀)
    (ProCoulomb4.K4Inclusion Q σ a₀ b₀ ha₀ hb₀)`.

The carriers `P = K4`, `Z` (the imaginary-self-dual H3 range), `V` (the imaginary H3 subspace) and
their normed instances in the hypothesis are those of the literal statement, read off its value.
The named maps are applied to the literal parameters by binder name (`applyByNames`); no carrier
map is elaborated in source. The proofs are `fun h => h`: the kernel checks at `addDecl` that the
hypothesis is well typed (the types of the named maps agree with the literal normed instances) and
that `Lnamed`, `Jnamed` are definitionally the literal `L`, `J`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.LiteralS02aIntake

open Lean Meta Elab Command

/-- Apply constant `c` to arguments chosen by binder name (`m`), synthesized instances, and then
`extra` in order. Universe levels are fixed by unifying the sorts of type binders. -/
private def applyByNames (c : Name) (m : Name → Option Expr) (extra : Array Expr) :
    MetaM Expr := do
  let info ← getConstInfo c
  let lvls ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  let mut e := mkConst c lvls
  let mut ty := info.type.instantiateLevelParams info.levelParams lvls
  let mut k := 0
  while ty.isForall do
    let .forallE nm d b bi := ty | throwError "unreachable"
    let v ← if bi.isInstImplicit then synthInstance (← instantiateMVars d) else
      match m nm with
      | some v => do
          if d.isSort then
            unless ← isDefEq d (← inferType v) do throwError "Universe mismatch at {nm}"
          pure v
      | none => do
          unless k < extra.size do throwError "Missing argument {nm} for {c}"
          k := k + 1
          pure extra[k-1]!
    e := mkApp e v
    ty := b.instantiate1 v
  unless k == extra.size do throwError "Unused arguments for {c}"
  instantiateMVars e

/-- Generate `literalS02a_of_named`, `literalS02a_iff_named` and `namedS02a`. -/
elab "define_literal_s02a_intake" : command => liftTermElabM do
  let lit ← getConstInfo ``S02bLiteralFromGradient.literalS02a
  let levels := lit.levelParams.map Level.param
  let ns ← getCurrNamespace
  let decls ← forallTelescope lit.type fun params _ => do
    let gard := (lit.value!.instantiateLevelParams lit.levelParams levels).beta params
    unless gard.isAppOfArity ``CoulombGardingBound.Garding 11 do
      throwError "Expected `Garding L J`"
    let ga := gard.getAppArgs
    unless ga[9]!.isAppOfArity ``ContinuousLinearMap.comp 24 do
      throwError "Expected `L = D ∘L (e⁻¹ ∘L (K4 ↪ ·))`"
    let J := ga[10]!
    unless J.isAppOfArity ``CoulombGardingBound.compCLM 12 do
      throwError "Expected `J = compCLM toH3 incl`"
    let mut names : Std.HashMap Name Expr := {}
    for x in params do
      names := names.insert (← x.fvarId!.getUserName) x
    let same : Name → Option Expr := fun nm => names[nm]?
    -- `imaginaryToH3` and `K4Inclusion` name the cover index `ι` and the H4 partition `ρ a b`.
    let low : Name → Option Expr := fun nm => match nm with
      | `ι => names[`κ]? | `J => names[`J₀]? | `ρ => names[`σ]? | `a => names[`a₀]?
      | `b => names[`b₀]? | `ha => names[`ha₀]? | `hb => names[`hb₀]? | nm => names[nm]?
    let lNamed ← applyByNames ``OriginalK4CoordinateMaps4.original_K4_dPlus same #[]
    let toH3 ← applyByNames ``MetricCotangentImaginaryH4.imaginaryToH3 low #[]
    let incl ← applyByNames ``ProCoulomb4.K4Inclusion low #[]
    let jNamed := mkAppN J.getAppFn (J.getAppArgs.extract 0 10 ++ #[toH3, incl])
    let hyp := mkAppN gard.getAppFn (ga.extract 0 9 ++ #[lNamed, jNamed])
    let concl := mkAppN (mkConst lit.name levels) params
    let ofNamed ← withLocalDeclD `h hyp fun h => do
      return (← mkForallFVars (params.push h) concl, ← mkLambdaFVars (params.push h) h)
    let toNamed ← withLocalDeclD `h concl fun h => mkLambdaFVars #[h] h
    let fromNamed ← withLocalDeclD `h hyp fun h => mkLambdaFVars #[h] h
    let iffType ← mkForallFVars params (mkApp2 (mkConst ``Iff) concl hyp)
    let iffValue ← mkLambdaFVars params
      (mkAppN (mkConst ``Iff.intro) #[concl, hyp, toNamed, fromNamed])
    let namedValue ← mkLambdaFVars params hyp
    return (ofNamed, (iffType, iffValue), namedValue)
  let ((ofType, ofValue), (iffType, iffValue), namedValue) := decls
  for e in [ofType, ofValue, iffType, iffValue, namedValue] do
    if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
  let nOf := ns ++ `literalS02a_of_named
  let nIff := ns ++ `literalS02a_iff_named
  let nNamed := ns ++ `namedS02a
  addDecl (.thmDecl {name := nOf, levelParams := lit.levelParams, type := ofType, value := ofValue})
  addDecl (.thmDecl {name := nIff, levelParams := lit.levelParams, type := iffType, value := iffValue})
  let dNamed : DefinitionVal := {name := nNamed, levelParams := lit.levelParams, type := lit.type, value := namedValue, hints := .regular 0, safety := .safe}
  addDecl (.defnDecl dNamed)

/- `literalS02a_of_named`, `literalS02a_iff_named` and `namedS02a`. -/
define_literal_s02a_intake

end IndexTheory.Index.LiteralS02aIntake
#lint- only unusedArguments simpNF synTaut
