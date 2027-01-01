import IndexTheory.Index.OriginalNativeBoundaryExcision
import IndexTheory.Index.SWCoefficientBoundCompactness4
import IndexTheory.Index.SWSelfPhaseDimension4
import IndexTheory.Index.SWReducibleExcisionGraph4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.SWNativeBoundaryExcision4
open scoped ContDiff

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

private abbrev actual_native_excision_package {P E F Z : Type*}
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
    (hg : ContDiff ℝ ∞ G) (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z:ℂ) • v) ((z:ℂ) • v)=B v v)
    (k : ℤ) (H : OriginalPhaseBoundaryModel.SelfPhaseData G f1 u k)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P) :=
  fun (η : Z)
    (hD : Function.Surjective (D (T3 (-η-c))))
    (hfinite : FiniteDimensional ℂ (D (T3 (-η-c))).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η})
    (hregular : ∀ y : P × E, u+y.2≠0 → G y=0 → f1 y=η →
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G f1 y)) =>
    OriginalNativeBoundaryExcision.exists_original_native_excision G f1 D L B c u
      hG hf1 hg hB hinv k H T3 hr hl (T3 (-η-c)) η
      (affine_value L T3 hr c η) hD hfinite hcompact hregular

/- The accepted actual self-phase theorem already supplies the named reference
index and both original curvature maps. Match its first residual map to the
literal 31-argument excision geometry and apply the generic proved model. -/
open Lean Meta Elab Command in
elab "derive_actual_native_boundary_excision " target:ident : command => do
  liftTermElabM do
    let original ← getConstInfo ``SWSelfPhaseDimension4.positive_self_phase_kernel_dimensions_of_hodge_inverse
    let graph ← getConstInfo ``SWReducibleExcisionGraph4.positive_reducible_excision_graph_of_hodge_inverse
    let generic ← getConstInfo ``actual_native_excision_package
    let some body := original.value? true | throwError "Expected proved actual self-phase dimension"
    let some graphBody := graph.value? | throwError "Expected actual complete original geometry"
    let count ← lambdaTelescope graphBody fun xs _ => pure xs.size
    let (value,type) ← lambdaTelescope body fun all package => do
      unless all.size==count+4 && package.isAppOfArity ``And.intro 4 do
        throwError "Expected original geometry, connectedness and SAME three T3 arguments"
      let pp := package.getAppArgs
      let phaseArgs := pp[2]!.getAppArgs
      unless phaseArgs.size==26 do throwError "Expected genuine self-phase reference index"
      let mut g := graphBody
      for a in all[:count] do
        unless g.isLambda do throwError "Expected exact original geometry"
        g := g.bindingBody!.instantiate1 a
      let gd := g.getAppArgs
      unless gd.size==31 do throwError "Expected original excision's 31 arguments"
      unless ← isDefEq gd[19]! phaseArgs[15]! do throwError "Different original Dirac equation"
      unless ← isDefEq gd[20]! phaseArgs[16]! do throwError "Different original curvature residual"
      let actual := mkAppN (mkConst original.name (original.levelParams.map Level.param)) all
      let selfData := mkAppN (mkConst ``And.left) #[pp[0]!,pp[1]!,actual]
      let supplied := gd ++ #[phaseArgs[24]!,selfData,all[count+1]!,all[count+2]!,all[count+3]!]
      let levels := g.getAppFn.constLevels!
      let mut t := generic.type.instantiateLevelParams generic.levelParams levels
      for a in supplied do
        unless t.isForall do throwError "Expected unchanged literal model argument"
        t := t.bindingBody!.instantiate1 a
      let value := mkAppN (mkConst generic.name levels) supplied
      return (← mkLambdaFVars all value,← mkForallFVars all t)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual original boundary model is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams:=original.levelParams,type,value})

derive_actual_native_boundary_excision positive_original_native_excision_boundary_of_hodge_inverse_and_compactness

/- Supply actual full-fiber compactness from the already proved spinor bound
and the remaining original coefficient H4 bound. Residual regularity is still
explicit and is distinct from curvature-only regularity at the reducible. -/
open Lean Meta Elab Command in
elab "derive_coefficient_native_boundary_excision " target:ident : command => do
  liftTermElabM do
    let raw ← getConstInfo ``positive_original_native_excision_boundary_of_hodge_inverse_and_compactness
    let graph ← getConstInfo ``SWReducibleExcisionGraph4.positive_reducible_excision_graph_of_hodge_inverse
    let compactInfo ← getConstInfo ``SWCoefficientBoundCompactness4.positive_solution_compactness_of_hodge_left_inverse_and_coefficient_bound
    let some graphBody := graph.value? | throwError "Expected actual original geometry"
    let count ← lambdaTelescope graphBody fun xs _ => pure xs.size
    unless raw.levelParams==compactInfo.levelParams do throwError "Different original universes"
    let applyType := fun (ty : Expr) (suppliedArgs : Array Expr) => do
      let mut t := ty
      for a in suppliedArgs do
        unless t.isForall do throwError "Expected literal actual compactness binder"
        t := t.bindingBody!.instantiate1 a
      pure t
    let (value,type) ← forallBoundedTelescope raw.type (some (count+4)) fun all rem => do
      let (value,type) ← forallBoundedTelescope rem (some 3) fun xs after => do
        unless xs.size==3 && after.isForall do throwError "Expected parameter and SAME onto finite Dirac kernel"
        let ca := all[:count].toArray ++ #[all[count+1]!,all[count+3]!,xs[0]!]
        let ct ← applyType compactInfo.type ca
        let (value,type) ← forallBoundedTelescope ct (some 3) fun bounds conclusion => do
          unless conclusion.isAppOfArity ``IsCompact 3 do throwError "Expected actual full-fiber compactness"
          let hc := mkAppN (mkConst compactInfo.name (raw.levelParams.map Level.param)) (ca ++ bounds)
          let value := mkAppN (mkConst raw.name (raw.levelParams.map Level.param)) (all ++ xs ++ #[hc])
          let type := after.bindingBody!.instantiate1 hc
          return (← mkLambdaFVars bounds value,← mkForallFVars bounds type)
        return (← mkLambdaFVars xs value,← mkForallFVars xs type)
      return (← mkLambdaFVars all value,← mkForallFVars all type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Actual coefficient/modelled image composition is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams:=raw.levelParams,type,value})

derive_coefficient_native_boundary_excision positive_original_native_excision_boundary_of_hodge_inverse_and_coefficient_bound
end IndexTheory.Index.SWNativeBoundaryExcision4
#lint- only unusedArguments simpNF synTaut
