import IndexTheory.Index.LiteralSWInputsBounded4Near
import IndexTheory.Index.CoulombGardingBound
import Mathlib.Tactic.Linter

/-! Near version of `LiteralSWInputsGarding4`: generated from `ActualSWIndexNonpositivity4Near`, so the S06 conjunct is `OrientableAtlasNear`, i.e. orientability only near compact subsets of the irreducible locus. -/

/-!
# S02 as a Gårding inequality plus injectivity on the Coulomb slice

`LiteralSWInputsBounded4.literalS02BS03S06` states S02 as the lower bound `‖v‖ ≤ c · ‖L v‖` for
the literal completed Coulomb d⁺ `L : K4 → Z`. By Peetre's lemma
(`CoulombGardingBound.boundedBelow_of_compact_error`) that bound follows from two more standard
statements:
- **S02a, Gårding inequality with compact error:** `‖v‖_{H4} ≤ K (‖L v‖_{H3} + ‖J v‖_{H3})`, where
  `J = imaginaryToH3 ∘ (K4 ↪ ·)` is the inclusion of `K4` into the imaginary H3 forms. It is
  compact by Codex's Rellich theorem `MetricCotangentImaginaryH4.isCompactOperator_imaginaryToH3`.
  This is the elliptic estimate for `d⁺ ⊕ δ` on 1-forms in Coulomb gauge.
- **S02b, injectivity of `L` on `K4`:** no nonzero imaginary H4 1-form `v` with `δ v = 0` and
  `d⁺ v = 0`. On a closed simply connected manifold with `b⁺ = 0` such a form is harmonic, and so
  vanishes.

The command generates:
- `literalS02GS03S06 (geometry) := (Gårding L J ∧ Injective L) ∧ ∃ β u, ∀ T3 hr hl, Compactness ∧ Orientability`;
- `literalS02BS03S06_of_garding (geometry) : literalS02GS03S06 (geometry) → literalS02BS03S06 (geometry)`;
- `literalS02GS03S06_of_bounded`: the converse. So the two forms are equivalent.

`L` and the slice inclusion are read off the literal statement, and the normed instances of the
H3 target off the type of `imaginaryToH3`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.LiteralSWInputsGarding4Near

open Lean Meta Elab Command Term

/-- `∃ x, b` for the free variable `x`, built without reducing the large statement. -/
private def mkExistsFVar (x b : Expr) : MetaM Expr := do
  let ty ← inferType x
  let lvl ← getLevel ty
  return mkAppN (mkConst ``Exists [lvl]) #[ty, ← mkLambdaFVars #[x] b]

/-- The normed instances of a carrier, read off its `NormedSpace.toModule` module instance. -/
private def normedInstances (modInst : Expr) : MetaM (Expr × Expr) := do
  unless modInst.isAppOfArity ``NormedSpace.toModule 5 do
    throwError "Expected a NormedSpace.toModule instance, got {modInst.getAppFn}"
  let sn := modInst.getAppArgs[3]!
  unless sn.isAppOfArity ``NormedAddCommGroup.toSeminormedAddCommGroup 2 do
    throwError "Expected NormedAddCommGroup.toSeminormedAddCommGroup"
  return (sn.getAppArgs[1]!, modInst.getAppArgs[4]!)

/-- Generate `literalS02GS03S06`, `literalS02BS03S06_of_garding` and
`literalS02GS03S06_of_bounded`. -/
elab "define_garding_inputs" : command => do
  liftTermElabM do
    let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
    let ns ← getCurrNamespace
    let predName := ns ++ `literalS02GS03S06
    let thmName := ns ++ `literalS02BS03S06_of_garding
    let levels := info.levelParams.map Level.param
    let decls ← forallTelescope info.type fun xs _ => do
      let n := xs.size
      unless n ≥ 9 do throwError "Unexpected literal theorem shape"
      let conn := xs[n-8]!
      let β := xs[n-7]!
      let u := xs[n-6]!
      let t3 := xs[n-5]!
      let hr := xs[n-4]!
      let hl := xs[n-3]!
      let p1 ← inferType xs[n-2]!
      let p2 ← inferType xs[n-1]!
      let t3Ty ← inferType t3
      unless t3Ty.isAppOfArity ``ContinuousLinearMap 13 do throwError "Expected T3 : Z →L[ℝ] P"
      let zTy := t3Ty.getAppArgs[5]!
      let pTy := t3Ty.getAppArgs[8]!
      let (nagZ, nsZ) ← normedInstances t3Ty.getAppArgs[11]!
      let (nagP, nsP) ← normedInstances t3Ty.getAppArgs[12]!
      let hrTy ← inferType hr
      let lhs := hrTy.getAppArgs[1]!
      unless lhs.isAppOf ``ContinuousLinearMap.comp do throwError "Expected L.comp T3"
      let L := lhs.getAppArgs[lhs.getAppNumArgs - 2]!
      unless L.isAppOf ``ContinuousLinearMap.comp do throwError "Expected L = T ∘ (e⁻¹ ∘ ι)"
      let innerComp := L.getAppArgs.back!
      unless innerComp.isAppOf ``ContinuousLinearMap.comp do throwError "Expected e⁻¹ ∘ ι"
      let incl := innerComp.getAppArgs.back!
      if (L.abstract #[conn, β, u]).hasLooseBVars then
        throwError "The Coulomb operator depends on the connectedness, β or u binder"
      let params := (xs.extract 0 (n-7)).filter (· != conn)
      let toH3 ← elabTermAndSynthesize (← `(MetricCotangentImaginaryH4.imaginaryToH3
        $(mkIdent `Q) $(mkIdent `σ) $(mkIdent `a₀) $(mkIdent `b₀) $(mkIdent `ha₀)
        $(mkIdent `hb₀))) none
      let hcpt ← elabTermAndSynthesize (← `(MetricCotangentImaginaryH4.isCompactOperator_imaginaryToH3
        $(mkIdent `Q) $(mkIdent `σ) $(mkIdent `a₀) $(mkIdent `b₀) $(mkIdent `ha₀)
        $(mkIdent `hb₀))) none
      let csP ← elabTermAndSynthesize (← `(CoulombBanach4.K4CompleteSpace
        $(mkIdent `Q) $(mkIdent `σ) $(mkIdent `a₀) $(mkIdent `b₀) $(mkIdent `ha₀)
        $(mkIdent `hb₀))) none
      let toH3 ← instantiateMVars toH3
      let hcpt ← instantiateMVars hcpt
      let csP ← instantiateMVars csP
      if toH3.hasMVar || hcpt.hasMVar || csP.hasMVar then throwError "Codex terms not determined"
      let toH3Ty ← whnfR (← inferType toH3)
      unless toH3Ty.isAppOfArity ``ContinuousLinearMap 13 do throwError "Expected imaginaryToH3 : →L"
      let ta := toH3Ty.getAppArgs
      let (wTy, topW, addW, modW) := (ta[5]!, ta[6]!, ta[7]!, ta[11]!)
      let (vTy, modV) := (ta[8]!, ta[12]!)
      -- The H3 target is a submodule; its normed group is synthesized, and its agreement with the
      -- topology in the type of `imaginaryToH3` is checked by the kernel.
      let nagV ← synthInstance (mkApp (mkConst ``NormedAddCommGroup [0]) vTy)
      let cArgs := #[pTy, vTy, nagP, nsP, nagV, modV, wTy, topW, addW, modW]
      let J := mkAppN (mkConst ``CoulombGardingBound.compCLM [0, 0, 0]) (cArgs ++ #[toH3, incl])
      let hJ := mkAppN (mkConst ``CoulombGardingBound.isCompactOperator_compCLM [0, 0, 0])
        (cArgs ++ #[toH3, hcpt, incl])
      let gArgs := #[pTy, zTy, vTy, nagP, nsP, nagZ, nsZ, nagV, modV]
      let gard := mkAppN (mkConst ``CoulombGardingBound.Garding [0, 0, 0]) (gArgs ++ #[L, J])
      let inj := mkAppN (mkConst ``CoulombGardingBound.InjectiveCLM [0, 0])
        #[pTy, zTy, nagP, nsP, nagZ, nsZ, L]
      let s02 := mkAppN (mkConst ``And) #[gard, inj]
      let pq := mkAppN (mkConst ``And) #[p1, p2]
      let allInv ← mkForallFVars #[t3, hr, hl] pq
      let exBU ← mkExistsFVar β (← mkExistsFVar u allInv)
      let predValue ← mkLambdaFVars params (mkAppN (mkConst ``And) #[s02, exBU])
      let predType ← mkForallFVars params (mkSort Level.zero)
      let newPred := mkAppN (mkConst predName levels) params
      let oldPred := mkAppN (mkConst ``LiteralSWInputsBounded4Near.literalS02BS03S06 levels) params
      let bb := mkAppN (mkConst ``CoulombInverseOfBound.BoundedBelow [0, 0])
        #[pTy, zTy, nagP, nsP, nagZ, nsZ, L]
      let thm ← withLocalDeclD `h newPred fun h => do
        let hs := mkAppN (mkConst ``And.left) #[s02, exBU, h]
        let hex := mkAppN (mkConst ``And.right) #[s02, exBU, h]
        let hb := mkAppN (mkConst ``CoulombGardingBound.boundedBelow_of_garding [0, 0, 0])
          (gArgs ++ #[csP, L, J, hJ, hs])
        let prf := mkAppN (mkConst ``And.intro) #[bb, exBU, hb, hex]
        return (← mkForallFVars (params.push h) oldPred, ← mkLambdaFVars (params.push h) prf)
      let conv ← withLocalDeclD `h oldPred fun h => do
        let hb := mkAppN (mkConst ``And.left) #[bb, exBU, h]
        let hex := mkAppN (mkConst ``And.right) #[bb, exBU, h]
        let hs := mkAppN (mkConst ``CoulombGardingBound.garding_and_injective_of_boundedBelow
          [0, 0, 0]) (gArgs ++ #[L, J, hb])
        let prf := mkAppN (mkConst ``And.intro) #[s02, exBU, hs, hex]
        return (← mkForallFVars (params.push h) newPred, ← mkLambdaFVars (params.push h) prf)
      return (predValue, predType, thm, conv)
    let (predValue, predType, (thmType, thmValue), (convType, convValue)) := decls
    for e in [predValue, predType, thmType, thmValue, convType, convValue] do
      if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
    let pdecl : DefinitionVal := {name := predName, levelParams := info.levelParams, type := predType, value := predValue, hints := .regular 0, safety := .safe}
    addDecl (.defnDecl pdecl)
    let tdecl : TheoremVal := {name := thmName, levelParams := info.levelParams, type := thmType, value := thmValue}
    addDecl (.thmDecl tdecl)
    let cdecl : TheoremVal := {name := ns ++ `literalS02GS03S06_of_bounded, levelParams := info.levelParams, type := convType, value := convValue}
    addDecl (.thmDecl cdecl)

/- `literalS02GS03S06`, `literalS02BS03S06_of_garding` and `literalS02GS03S06_of_bounded`. -/
define_garding_inputs

end IndexTheory.Index.LiteralSWInputsGarding4Near
#lint- only unusedArguments simpNF checkType synTaut
