import IndexTheory.Index.ActualSWIndexNonpositivity4Near
import Mathlib.Tactic.Linter

/-! Near version of `LiteralSWInputs4`: generated from `ActualSWIndexNonpositivity4Near`, so the S06 conjunct is `OrientableAtlasNear`, i.e. orientability only near compact subsets of the irreducible locus. -/

/-!
# Named S02/S03/S06 inputs of the literal SW index bound

`ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse` has the shape
`∀ (geometry) [ConnectedSpace M] β u T3 hr hl, Compactness → Orientability → index ≤ 0`,
stated on the literal carriers. Its carrier types and premises are too large to write by hand,
and re-elaborating them by hand produces different instance paths.

This file therefore *generates* two declarations from that exact type:
- `literalS02S03S06 (geometry) := ∃ β u T3 hr hl, Compactness ∧ Orientability`: for the given
  geometric data there are a background form `β`, a spinor `u` and a Coulomb inverse `T3` with
  its two inverse laws (S02), such that every literal solution fibre is compact (S03) and every
  irreducible witness atlas is orientable (S06);
- `literal_index_nonpos_of_inputs (geometry) : literalS02S03S06 (geometry) → index ≤ 0`, proved
  by eliminating the existentials and applying the literal theorem.

Both are built mechanically from the binder domains and conclusion of the literal theorem, so
they add nothing beyond its premises. The conclusion `index ≤ 0` mentions only the geometric
data (the H1 Dirac operator of the reference connection).
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.LiteralSWInputs4Near

open Lean Meta Elab Command

/-- `∃ x, b` for the free variable `x`, built without reducing the large statement. -/
private def mkExistsFVar (x b : Expr) : MetaM Expr := do
  let ty ← inferType x
  let u ← getLevel ty
  return mkAppN (mkConst ``Exists [u]) #[ty, ← mkLambdaFVars #[x] b]

/-- Eliminate `h : ∃ x, p x` into the goal `goal`, continuing with `k x hx`. -/
private partial def elimExists (h goal : Expr) (k : Expr → Expr → MetaM Expr) : MetaM Expr := do
  let hty ← whnf (← instantiateMVars (← inferType h))
  unless hty.isAppOfArity ``Exists 2 do throwError "Expected an existential"
  let α := hty.getAppArgs[0]!
  let p := hty.getAppArgs[1]!
  let u ← getLevel α
  let body ← withLocalDeclD `x α fun x => do
    withLocalDeclD `hx (mkApp p x).headBeta fun hx => do
      mkLambdaFVars #[x, hx] (← k x hx)
  return mkAppN (mkConst ``Exists.elim [u]) #[α, p, goal, h, body]

/-- Generate `literalS02S03S06` and `literal_index_nonpos_of_inputs`. -/
elab "define_literal_inputs" : command => do
  liftTermElabM do
    let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
    let ns ← getCurrNamespace
    let predName := ns ++ `literalS02S03S06
    let thmName := ns ++ `literal_index_nonpos_of_inputs
    let levels := info.levelParams.map Level.param
    let (predValue, predType) ← forallTelescope info.type fun xs _ => do
      let n := xs.size
      unless n ≥ 7 do throwError "Expected β, u, T3, two inverse laws and two premises"
      let p1 ← inferType xs[n-2]!
      let p2 ← inferType xs[n-1]!
      -- No `containsFVar` scans: these statements are heavily shared DAGs, and tree traversal
      -- is exponential on them. Independence is enforced by the closedness check and the kernel.
      let mut e := mkAppN (mkConst ``And) #[p1,p2]
      for i in [0:5] do
        e ← mkExistsFVar xs[n-3-i]! e
      let conn := xs[n-8]!
      unless (← inferType conn).isAppOf ``ConnectedSpace do throwError "Expected [ConnectedSpace M]"
      let params := (xs.extract 0 (n-7)).filter (· != conn)
      return (← mkLambdaFVars params e, ← mkForallFVars params (mkSort Level.zero))
    unless !predValue.hasMVar && !predValue.hasFVar && !predType.hasMVar && !predType.hasFVar do
      throwError "Generated predicate is not closed"
    let pdecl : DefinitionVal := {name := predName, levelParams := info.levelParams, type := predType, value := predValue, hints := .regular 0, safety := .safe}
    addDecl (.defnDecl pdecl)
    let (thmValue, thmType) ← forallTelescope info.type fun xs concl => do
      let n := xs.size
      let params := xs.extract 0 (n-7)
      let pred := mkAppN (mkConst predName levels) (params.filter (· != xs[n-8]!))
      withLocalDeclD `h pred fun h => do
        let lit := mkAppN (mkConst info.name levels) params
        let proof ← elimExists h concl fun β hβ =>
          elimExists hβ concl fun u hu =>
          elimExists hu concl fun t3 ht3 =>
          elimExists ht3 concl fun hr hhr =>
          elimExists hhr concl fun hl hP => do
            let pty ← instantiateMVars (← inferType hP)
            unless pty.isAppOfArity ``And 2 do throwError "Expected the premise conjunction"
            let a := pty.getAppArgs[0]!
            let b := pty.getAppArgs[1]!
            let h1 := mkAppN (mkConst ``And.left) #[a, b, hP]
            let h2 := mkAppN (mkConst ``And.right) #[a, b, hP]
            return mkAppN lit #[β, u, t3, hr, hl, h1, h2]
        return (← mkLambdaFVars (params.push h) proof, ← mkForallFVars (params.push h) concl)
    unless !thmValue.hasMVar && !thmValue.hasFVar && !thmType.hasMVar && !thmType.hasFVar do
      throwError "Generated theorem is not closed"
    addDecl (.thmDecl {name := thmName, levelParams := info.levelParams, type := thmType, value := thmValue})

/- `literalS02S03S06` (the named S02/S03/S06 inputs) and `literal_index_nonpos_of_inputs`. -/
define_literal_inputs

end IndexTheory.Index.LiteralSWInputs4Near
#lint- only unusedArguments simpNF checkType synTaut
