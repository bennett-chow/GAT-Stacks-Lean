import IndexTheory.Index.OriginalSameGraphRetained
import IndexTheory.Index.SWBoundedSolutionCompactness4
import IndexTheory.Index.SWReducibleExcisionGraph4
import IndexTheory.Index.SWRegularReducible4
import IndexTheory.Index.QuadraticCircleCompatibility4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.SWOriginalSameGraphRetained4
open Set Topology
open scoped ContDiff
private theorem originalTower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance
private theorem originalNormedTower {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance
private theorem affine_value {P Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : P →L[ℝ] Z) (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z) (c η : Z) :
    -(c+L (T3 (-η-c)))=η := by
  have h := congrArg (fun A : Z →L[ℝ] Z => A (-η-c)) hr
  change L (T3 (-η-c))=(-η-c) at h
  rw [h]
  abel
private abbrev actual_original_same_graph_retained_package {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v) :=
  fun (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P) (η : Z)
    (hD : Function.Surjective (D (T3 (-η-c))))
    (hfinite : FiniteDimensional ℂ (D (T3 (-η-c))).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η}) =>
      OriginalSameGraphRetained.exists_original_same_graph_retained G f1 D L B c u hG hf1 hg hB hinv
        T3 hr hl (T3 (-η-c)) η (affine_value L T3 hr c η) hD hfinite hcompact

/- Specialize the already proved generic theorem using exactly the existing
geometric theorem's stored parameters. addDecl submits an ordinary theorem
term and type to Lean's kernel; it does not install an axiom or a trusted proof.
This avoids asking the term elaborator to reconstruct huge norm dictionaries. -/
open Lean Meta Elab Command in
elab "specialize_original_same_graph_retained_frontier " target:ident : command => do
  liftTermElabM do
    let old ← getConstInfo ``SWReducibleExcisionGraph4.positive_reducible_excision_graph_of_hodge_inverse
    let some body := old.value? | throwError "Expected actual geometric theorem body"
    let (value, type) ← lambdaTelescope body fun geometry package => do
      let data := package.getAppArgs
      unless data.size == 31 && package.getAppFn.isConst do
        throwError "Expected unchanged 31-argument actual geometry package"
      let c := mkConst ``actual_original_same_graph_retained_package package.getAppFn.constLevels!
      let mut remaining := (← getConstInfo ``actual_original_same_graph_retained_package).type
      remaining := remaining.instantiateLevelParams
        (← getConstInfo ``actual_original_same_graph_retained_package).levelParams package.getAppFn.constLevels!
      for a in data do
        unless remaining.isForall do throwError "Expected literal generic prefix binder"
        remaining := remaining.bindingBody!.instantiate1 a
      return (← mkLambdaFVars geometry (mkAppN c data), ← mkForallFVars geometry remaining)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Specialization is not a closed kernel term"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl { name, levelParams := old.levelParams, type, value })

specialize_original_same_graph_retained_frontier positive_original_same_graph_retained_compact_projective_frontier_of_hodge_inverse_and_compactness
/- Join the already checked actual compactness theorem at its literal five
uniform-bound premises. The proof term is assembled from ordinary applications
and conjunction projection and submitted to the kernel with its explicit type. -/
open Lean Meta Elab Command in
elab "derive_original_same_graph_retained_bounded_frontier " target:ident : command => do
  liftTermElabM do
    let raw ← getConstInfo ``positive_original_same_graph_retained_compact_projective_frontier_of_hodge_inverse_and_compactness
    let geom ← getConstInfo ``SWReducibleExcisionGraph4.positive_reducible_excision_graph_of_hodge_inverse
    let compactInfo ← getConstInfo ``SWBoundedSolutionCompactness4.positive_solution_compactness_of_hodge_left_inverse_and_bounds
    let some geomBody := geom.value? | throwError "Expected actual geometry abstraction"
    let count ← lambdaTelescope geomBody fun xs _ => pure xs.size
    unless raw.levelParams == compactInfo.levelParams do throwError "Different actual universe binders"
    let rawConst := mkConst raw.name (raw.levelParams.map Level.param)
    let compactConst := mkConst compactInfo.name (raw.levelParams.map Level.param)
    let applyStoredType := fun (ty : Expr) (xs : Array Expr) => do
      let mut t := ty
      for x in xs do
        unless t.isForall do throwError "Expected explicit original-carrier binder"
        t := t.bindingBody!.instantiate1 x
      pure t
    let (value,type) ← forallBoundedTelescope raw.type (some count) fun geometry rem => do
      let compactTy ← applyStoredType compactInfo.type geometry
      let (value,type) ← forallBoundedTelescope rem (some 6) fun xs rawCompact => do
        let cargs := #[xs[0]!,xs[2]!,xs[3]!]
        let cty ← applyStoredType compactTy cargs
        unless cty.isAppOfArity ``And 2 do throwError "Expected original subsequence/compactness conjunction"
        let cp := mkAppN compactConst (geometry ++ cargs)
        let kc := mkAppN (mkConst ``And.right) #[cty.getAppArgs[0]!,cty.getAppArgs[1]!,cp]
        let (value,type) ← forallBoundedTelescope cty.getAppArgs[1]! (some 5) fun ys conclusion => do
          unless conclusion.isAppOfArity ``IsCompact 3 && rawCompact.isForall do
            throwError "Expected literal uniform bounds concluding actual compactness"
          let hc := mkAppN kc ys
          let value := mkAppN rawConst (geometry ++ xs ++ #[hc])
          let type := rawCompact.bindingBody!.instantiate1 hc
          return (← mkLambdaFVars ys value, ← mkForallFVars ys type)
        return (← mkLambdaFVars xs value, ← mkForallFVars xs type)
      return (← mkLambdaFVars geometry value, ← mkForallFVars geometry type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Bounded composition is not a closed kernel term"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl { name, levelParams := raw.levelParams, type, value })

derive_original_same_graph_retained_bounded_frontier positive_original_same_graph_retained_compact_projective_frontier_of_hodge_inverse_and_bounds
end IndexTheory.Index.SWOriginalSameGraphRetained4
#lint- only unusedArguments simpNF synTaut
