import IndexTheory.Index.LiteralSWInputs4Near
import IndexTheory.Index.CoulombInverseOfBound
import Mathlib.Tactic.Linter

/-! Near version of `LiteralSWInputsBounded4`: generated from `ActualSWIndexNonpositivity4Near`, so the S06 conjunct is `OrientableAtlasNear`, i.e. orientability only near compact subsets of the irreducible locus. -/

/-!
# S02 as a lower bound for the literal Coulomb d⁺

In `LiteralSWInputs4.literalS02S03S06` the input S02 is a two-sided bounded inverse `T3` of the
literal completed Coulomb d⁺ `L : K4 → Z`, and S03/S06 are stated for that `T3`. Here `L` is
the operator in the inverse laws of the literal theorem: Codex's completed d⁺ composed with
`realToImaginaryH4.symm` and the inclusion of `K4`. It does not depend on `β` or `u`.

This file generates, from the exact type of the literal theorem:
- `literalS02BS03S06 (geometry) := BoundedBelow L ∧ ∃ β u, ∀ T3 hr hl, Compactness ∧ Orientability`.
  S02 becomes the analytic estimate `‖v‖ ≤ c · ‖L v‖` on `K4`, and S03/S06 are required for
  every two-sided inverse.
- `literalS02S03S06_of_bounded (geometry) hd h : literalS02S03S06 (geometry)`. Given the dense
  range `hd` of `L`, the bounded form gives the original form
  (`CoulombInverseOfBound.exists_forall_inverse`).
- `literalS02BS03S06_of_literalS02S03S06`: the converse. An inverse gives the bound, and it is
  unique (`CoulombInverseOfBound.boundedBelow_and_forall_of_exists`). So the two forms are
  equivalent given density.

The operator, its carriers and their normed instances are read off the literal statement, not
re-elaborated. The completeness instances are Codex's `CoulombBanach4.K4CompleteSpace` and
`SWCurvatureFredholm4.targetComplete`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.LiteralSWInputsBounded4Near

open Lean Meta Elab Command Term

/-- `∃ x, b` for the free variable `x`, built without reducing the large statement. -/
private def mkExistsFVar (x b : Expr) : MetaM Expr := do
  let ty ← inferType x
  let lvl ← getLevel ty
  return mkAppN (mkConst ``Exists [lvl]) #[ty, ← mkLambdaFVars #[x] b]

/-- `Exists.intro` with motive `fun x => b` (for the free variable `x`), witness `w`, proof `h`. -/
private def mkExistsIntroFVar (x b w h : Expr) : MetaM Expr := do
  let ty ← inferType x
  let lvl ← getLevel ty
  return mkAppN (mkConst ``Exists.intro [lvl]) #[ty, ← mkLambdaFVars #[x] b, w, h]

/-- `Exists.elim` of `h : ∃ x, b` into `goal`. The minor premise binds the fvar `x` itself and
a new hypothesis `hx : b`, passed to `k`. -/
private def mkExistsElimFVar (x b goal h : Expr) (k : Expr → MetaM Expr) : MetaM Expr := do
  let ty ← inferType x
  let lvl ← getLevel ty
  withLocalDeclD `hx b fun hx => do
    let minor ← mkLambdaFVars #[x, hx] (← k hx)
    return mkAppN (mkConst ``Exists.elim [lvl]) #[ty, ← mkLambdaFVars #[x] b, goal, h, minor]

/-- The normed instances of a carrier, read off its `NormedSpace.toModule` module instance. -/
private def normedInstances (modInst : Expr) : MetaM (Expr × Expr) := do
  unless modInst.isAppOfArity ``NormedSpace.toModule 5 do
    throwError "Expected a NormedSpace.toModule instance"
  let sn := modInst.getAppArgs[3]!
  unless sn.isAppOfArity ``NormedAddCommGroup.toSeminormedAddCommGroup 2 do
    throwError "Expected NormedAddCommGroup.toSeminormedAddCommGroup"
  return (sn.getAppArgs[1]!, modInst.getAppArgs[4]!)

/-- Generate `literalS02BS03S06`, `literalS02S03S06_of_bounded` and
`literalS02BS03S06_of_literalS02S03S06`. -/
elab "define_bounded_inputs" : command => do
  liftTermElabM do
    let info ← getConstInfo ``ActualSWIndexNonpositivity4Near.positive_index_nonpos_of_hodge_inverse
    let ns ← getCurrNamespace
    let predName := ns ++ `literalS02BS03S06
    let fwdName := ns ++ `literalS02S03S06_of_bounded
    let bwdName := ns ++ `literalS02BS03S06_of_literalS02S03S06
    let levels := info.levelParams.map Level.param
    let decls ← forallTelescope info.type fun xs _ => do
      let n := xs.size
      unless n ≥ 9 do throwError "Unexpected literal theorem shape"
      let conn := xs[n-8]!
      unless (← inferType conn).isAppOf ``ConnectedSpace do throwError "Expected [ConnectedSpace M]"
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
      unless hrTy.isAppOfArity ``Eq 3 do throwError "Expected the right inverse law"
      let lhs := hrTy.getAppArgs[1]!
      unless lhs.isAppOf ``ContinuousLinearMap.comp do throwError "Expected L.comp T3"
      let L := lhs.getAppArgs[lhs.getAppNumArgs - 2]!
      if (L.abstract #[conn, β, u]).hasLooseBVars then
        throwError "The Coulomb operator depends on the connectedness, β or u binder"
      let params := (xs.extract 0 (n-7)).filter (· != conn)
      let csP ← elabTermAndSynthesize (← `(CoulombBanach4.K4CompleteSpace
        $(mkIdent `Q) $(mkIdent `σ) $(mkIdent `a₀) $(mkIdent `b₀) $(mkIdent `ha₀)
        $(mkIdent `hb₀))) none
      let csZ ← elabTermAndSynthesize (← `(SWCurvatureFredholm4.targetComplete
        $(mkIdent `C) $(mkIdent `g) $(mkIdent `ρ) $(mkIdent `a) $(mkIdent `b) $(mkIdent `ha)
        $(mkIdent `hb))) none
      let csP ← instantiateMVars csP
      let csZ ← instantiateMVars csZ
      if csP.hasMVar || csZ.hasMVar then throwError "Completeness instances not determined"
      let gArgs := #[pTy, zTy, nagP, nsP, nagZ, nsZ, L]
      let bb := mkAppN (mkConst ``CoulombInverseOfBound.BoundedBelow [0, 0]) gArgs
      let pq := mkAppN (mkConst ``And) #[p1, p2]
      let phi ← mkLambdaFVars #[t3, hr, hl] pq
      let allInv ← mkForallFVars #[t3, hr, hl] pq
      let exInv ← mkExistsFVar t3 (← mkExistsFVar hr (← mkExistsFVar hl pq))
      -- The predicate `BoundedBelow L ∧ ∃ β u, ∀ T3 hr hl, P1 ∧ P2`.
      let exBU ← mkExistsFVar β (← mkExistsFVar u allInv)
      let newBody := mkAppN (mkConst ``And) #[bb, exBU]
      let predValue ← mkLambdaFVars params newBody
      let predType ← mkForallFVars params (mkSort Level.zero)
      let newPred := mkAppN (mkConst predName levels) params
      let oldPred := mkAppN (mkConst ``LiteralSWInputs4Near.literalS02S03S06 levels) params
      let oldBody ← mkExistsFVar β (← mkExistsFVar u exInv)
      -- Forward: density and the bounded form give the original form.
      let gen := mkAppN (mkConst ``CoulombInverseOfBound.exists_forall_inverse [0, 0])
        (gArgs ++ #[csP, csZ])
      let hdTy := (← whnfCore (← inferType gen)).bindingBody!.bindingDomain!
      let fwd ← withLocalDeclD `hd hdTy fun hd => withLocalDeclD `h newPred fun h => do
        let hb := mkAppN (mkConst ``And.left) #[bb, exBU, h]
        let hex := mkAppN (mkConst ``And.right) #[bb, exBU, h]
        let prf ← mkExistsElimFVar β (← mkExistsFVar u allInv) oldBody hex fun hβ =>
          mkExistsElimFVar u allInv oldBody hβ fun hu => do
            let innerEx := mkAppN gen #[hb, hd, phi, hu]
            mkExistsIntroFVar β (← mkExistsFVar u exInv) β
              (← mkExistsIntroFVar u exInv u innerEx)
        return (← mkForallFVars (params ++ #[hd, h]) oldPred, ← mkLambdaFVars (params ++ #[hd, h]) prf)
      -- Backward: the original form gives the bounded form.
      let conv := mkAppN (mkConst ``CoulombInverseOfBound.boundedBelow_and_forall_of_exists [0, 0])
        gArgs
      let bwd ← withLocalDeclD `h oldPred fun h => do
        let prf ← mkExistsElimFVar β (← mkExistsFVar u exInv) newBody h fun hβ =>
          mkExistsElimFVar u exInv newBody hβ fun hu => do
            let r := mkAppN conv #[phi, hu]
            let rTy := mkAppN (mkConst ``And) #[bb, allInv]
            let hb := mkAppN (mkConst ``And.left) #[bb, allInv, r]
            let hall := mkAppN (mkConst ``And.right) #[bb, allInv, r]
            let _ := rTy
            let ex ← mkExistsIntroFVar β (← mkExistsFVar u allInv) β
              (← mkExistsIntroFVar u allInv u hall)
            return mkAppN (mkConst ``And.intro) #[bb, exBU, hb, ex]
        return (← mkForallFVars (params.push h) newPred, ← mkLambdaFVars (params.push h) prf)
      return (predValue, predType, fwd, bwd)
    let (predValue, predType, (fwdType, fwdValue), (bwdType, bwdValue)) := decls
    for e in [predValue, predType, fwdType, fwdValue, bwdType, bwdValue] do
      if e.hasMVar || e.hasFVar then throwError "Generated declaration is not closed"
    let pdecl : DefinitionVal := {name := predName, levelParams := info.levelParams, type := predType, value := predValue, hints := .regular 0, safety := .safe}
    addDecl (.defnDecl pdecl)
    let fdecl : TheoremVal := {name := fwdName, levelParams := info.levelParams, type := fwdType, value := fwdValue}
    addDecl (.thmDecl fdecl)
    let bdecl : TheoremVal := {name := bwdName, levelParams := info.levelParams, type := bwdType, value := bwdValue}
    addDecl (.thmDecl bdecl)

/- `literalS02BS03S06`, `literalS02S03S06_of_bounded` and
`literalS02BS03S06_of_literalS02S03S06`. -/
define_bounded_inputs

end IndexTheory.Index.LiteralSWInputsBounded4Near
#lint- only unusedArguments simpNF checkType synTaut
