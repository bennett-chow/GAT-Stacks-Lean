import IndexTheory.Index.LiteralSWInputsGarding4Near
import IndexTheory.Index.SWCoefficientBoundCompactness4
import Mathlib.Tactic.Linter

/-! Near version of `LiteralSWInputsH4Bound4`: generated from `ActualSWIndexNonpositivity4Near`, so the S06 conjunct is `OrientableAtlasNear`, i.e. orientability only near compact subsets of the irreducible locus. -/

/-!
# S03 as a uniform H4 bound on the literal solution fibres

In `LiteralSWInputsGarding4.literalS02GS03S06` the input S03 is compactness of every literal SW
solution fibre `{x | G x = 0 ∧ f1 x = η}`. Codex proves that compactness from a left inverse of
the Coulomb d⁺ and a uniform bound on the H4 norm of the connection coefficient over the fibre:
`SWCoefficientBoundCompactness4.positive_solution_compactness_of_hodge_left_inverse_and_coefficient_bound`.
The physical L² bound on the spinor that this needs is supplied there by the proved
Weitzenböck estimate.

This file generates, from the exact types of the literal theorem and of Codex's compactness
theorem:
- `literalS02GS03BS06 (geometry) := S02 ∧ ∃ β u, (∀ η, ∃ R, 0 ≤ R ∧ ∀ x, G x = 0 → f1 x = η → ‖coefficient x‖ ≤ R) ∧ ∀ T3 hr hl, Orientability`.
  It is `literalS02GS03S06` with S03 replaced by the uniform coefficient-H4 bound, which is the
  standard a priori estimate.
- `literalS02GS03S06_of_h4bound (geometry) : literalS02GS03BS06 (geometry) → literalS02GS03S06 (geometry)`.
  For every Coulomb inverse, its left inverse law and the bound give compactness, by Codex's
  theorem.

The S02 conjunct and the existential structure are read off the definition of
`literalS02GS03S06`, so they are syntactically identical to it.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace IndexTheory.Index.LiteralSWInputsH4Bound4Near

open Lean Meta Elab Command Term

/-- `∃ x, b` for the free variable `x`, built without reducing the large statement. -/
private def mkExistsFVar (x b : Expr) : MetaM Expr := do
  let ty ← inferType x
  let lvl ← getLevel ty
  return mkAppN (mkConst ``Exists [lvl]) #[ty, ← mkLambdaFVars #[x] b]

/-- `Exists.elim` of `h : ∃ x, b` into `goal`; the minor premise binds the fvar `x` itself and a
new hypothesis `hx : b`, passed to `k`. -/
private def mkExistsElimFVar (x b goal h : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  let ty ← inferType x
  let lvl ← getLevel ty
  withLocalDeclD `hx b fun hx => do
    let minor ← mkLambdaFVars #[x, hx] (← k hx)
    return mkAppN (mkConst ``Exists.elim [lvl]) #[ty, ← mkLambdaFVars #[x] b, goal, h, minor]

/-- `Exists.intro` with the given motive (a lambda), witness and proof. -/
private def mkExistsIntro (motive w h : Expr) : MetaM Expr := do
  let ty := motive.bindingDomain!
  let lvl ← getLevel ty
  return mkAppN (mkConst ``Exists.intro [lvl]) #[ty, motive, w, h]

/-- Generate `literalS02GS03BS06` and `literalS02GS03S06_of_h4bound`. -/
elab "define_h4bound_inputs" : command => do
  liftTermElabM do
    let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
    let oldInfo ← getConstInfo ``LiteralSWInputsGarding4Near.literalS02GS03S06
    let ns ← getCurrNamespace
    let predName := ns ++ `literalS02GS03BS06
    let thmName := ns ++ `literalS02GS03S06_of_h4bound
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
      let params := (xs.extract 0 (n-7)).filter (· != conn)
      -- The old predicate, unfolded: `And s02 exBU`.
      let oldBody := (oldInfo.value!.instantiateLevelParams oldInfo.levelParams levels).beta params
      unless oldBody.isAppOfArity ``And 2 do throwError "Expected the old predicate body"
      let s02 := oldBody.getAppArgs[0]!
      let exBU := oldBody.getAppArgs[1]!
      unless exBU.isAppOfArity ``Exists 2 do throwError "Expected ∃ β"
      let motB := exBU.getAppArgs[1]!
      let exU := motB.bindingBody!.instantiate1 β
      unless exU.isAppOfArity ``Exists 2 do throwError "Expected ∃ u"
      let motU := exU.getAppArgs[1]!
      -- Codex's compactness theorem at the same geometry, β and u.
      let cmp ← elabTermAndSynthesize (← `(SWCoefficientBoundCompactness4.positive_solution_compactness_of_hodge_left_inverse_and_coefficient_bound
        $(mkIdent `C) $(mkIdent `g) $(mkIdent `q) $(mkIdent `hm) $(mkIdent `hq) $(mkIdent `ρ)
        $(mkIdent `a) $(mkIdent `b) $(mkIdent `ha) $(mkIdent `hb) $(mkIdent `Q) $(mkIdent `σ)
        $(mkIdent `a₀) $(mkIdent `b₀) $(mkIdent `ha₀) $(mkIdent `hb₀) $(mkIdent `β) $(mkIdent `u))) none
      let cmp ← instantiateMVars cmp
      if cmp.hasMVar then throwError "Compactness theorem application not determined"
      let cmpTy ← instantiateMVars (← inferType cmp)
      forallBoundedTelescope cmpTy (some 6) fun ys _ => do
        unless ys.size == 6 do throwError "Expected T3 hl η R hR ha"
        let (t3', hl', η', rR, hR, hA) := (ys[0]!, ys[1]!, ys[2]!, ys[3]!, ys[4]!, ys[5]!)
        let hATy ← inferType hA
        if (hATy.abstract #[t3', hl']).hasLooseBVars then
          throwError "The coefficient bound depends on the Coulomb inverse"
        -- S03': ∀ η, ∃ R, ∃ (_ : 0 ≤ R), ∀ x, G x = 0 → f1 x = η → ‖coefficient x‖ ≤ R
        let boundAt ← mkExistsFVar rR (← mkExistsFVar hR hATy)
        let s03 ← mkForallFVars #[η'] boundAt
        -- The new predicate.
        let p2All ← mkForallFVars #[t3, hr, hl] p2
        let innerP := mkAppN (mkConst ``And) #[s03, p2All]
        let newEx ← mkExistsFVar β (← mkExistsFVar u innerP)
        let newBody := mkAppN (mkConst ``And) #[s02, newEx]
        let predValue ← mkLambdaFVars params newBody
        let predType ← mkForallFVars params (mkSort Level.zero)
        let newPred := mkAppN (mkConst predName levels) params
        let oldPred := mkAppN (mkConst oldInfo.name levels) params
        -- The theorem: the new predicate gives the old one.
        let thm ← withLocalDeclD `h newPred fun h => do
          let hs02 := mkAppN (mkConst ``And.left) #[s02, newEx, h]
          let hex := mkAppN (mkConst ``And.right) #[s02, newEx, h]
          let prf ← mkExistsElimFVar β (← mkExistsFVar u innerP) exBU hex fun hβ =>
            mkExistsElimFVar u innerP exBU hβ fun hu => do
              let h03 := mkAppN (mkConst ``And.left) #[s03, p2All, hu]
              let hall := mkAppN (mkConst ``And.right) #[s03, p2All, hu]
              -- For the literal T3, hr, hl: compactness at every η from the bound.
              let p1At ← instantiateForall p1 #[η']
              let elimR ← mkExistsElimFVar rR (← mkExistsFVar hR hATy) p1At (mkApp h03 η')
                fun hRex => mkExistsElimFVar hR hATy p1At hRex fun hAprf =>
                  pure (mkAppN cmp #[t3, hl, η', rR, hR, hAprf])
              let p1Fun ← mkLambdaFVars #[η'] elimR
              let both := mkAppN (mkConst ``And.intro)
                #[p1, p2, p1Fun, mkAppN hall #[t3, hr, hl]]
              let allPrf ← mkLambdaFVars #[t3, hr, hl] both
              let introU ← mkExistsIntro motU u allPrf
              mkExistsIntro motB β introU
          let full := mkAppN (mkConst ``And.intro) #[s02, exBU, hs02, prf]
          return (← mkForallFVars (params.push h) oldPred, ← mkLambdaFVars (params.push h) full)
        return (predValue, predType, thm)
    let (predValue, predType, (thmType, thmValue)) := decls
    for e in [predValue, predType, thmType, thmValue] do
      if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
    let pdecl : DefinitionVal := {name := predName, levelParams := info.levelParams, type := predType, value := predValue, hints := .regular 0, safety := .safe}
    addDecl (.defnDecl pdecl)
    let tdecl : TheoremVal := {name := thmName, levelParams := info.levelParams, type := thmType, value := thmValue}
    addDecl (.thmDecl tdecl)

/- `literalS02GS03BS06` and `literalS02GS03S06_of_h4bound`. -/
define_h4bound_inputs

end IndexTheory.Index.LiteralSWInputsH4Bound4Near
#lint- only unusedArguments simpNF checkType synTaut
