import IndexTheory.Index.SWUniformSpinorBound4
import IndexTheory.Index.SWBoundedSolutionCompactness4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.SWCoefficientBoundCompactness4

private theorem compactness_of_proved_physical_bound
    {X F Z A V : Type*} [TopologicalSpace X] [Norm A] [Norm V]
    (G : X → F) (f : X → Z) (zeroF : F) (η : Z)
    (coefficient : X → A) (physical : X → V)
    (hc : ∀ R B : ℝ, 0 ≤ R → 0 ≤ B →
      (∀ x, G x=zeroF → f x=η → ‖coefficient x‖≤R ∧ ‖physical x‖≤B) →
      IsCompact {x | G x=zeroF ∧ f x=η})
    (hs : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, G x=zeroF → f x=η → ‖physical x‖≤B)
    (R : ℝ) (hR : 0 ≤ R)
    (ha : ∀ x, G x=zeroF → f x=η → ‖coefficient x‖≤R) :
    IsCompact {x | G x=zeroF ∧ f x=η} := by
  obtain ⟨B,hB,hbound⟩ := hs
  exact hc R B hR hB (fun x hG hf => ⟨ha x hG hf,hbound x hG hf⟩)

/- The genuine analytic spinor bound is substituted into the already proved
actual compactness theorem. Only its coefficient-H4 bound and actual T3 law
remain. All maps, norms and parameter carriers are read from those literal
statements and the final closed theorem is checked by the kernel. -/
open Lean Meta Elab Command in
elab "derive_coefficient_only_compactness " target:ident : command => do
  liftTermElabM do
    let spin ← getConstInfo ``SWUniformSpinorBound4.positive_uniform_physical_spinor_bound
    let compactInfo ← getConstInfo
      ``SWBoundedSolutionCompactness4.positive_solution_compactness_of_hodge_left_inverse_and_bounds
    unless spin.levelParams == compactInfo.levelParams do
      throwError "Expected identical original geometric universe parameters"
    let some spinBody := spin.value? | throwError "Expected actual physical-spinor producer"
    let count ← lambdaTelescope spinBody fun xs _ => pure xs.size
    let levels := spin.levelParams.map Level.param
    let spinConst := mkConst spin.name levels
    let compactConst := mkConst compactInfo.name levels
    let applyStoredType := fun (ty : Expr) (xs : Array Expr) => do
      let mut t := ty
      for x in xs do
        unless t.isForall do throwError "Expected original geometric binder"
        t := t.bindingBody!.instantiate1 x
      pure t
    let (value,type) ← forallBoundedTelescope spin.type (some count) fun geometry _ => do
      let compactTy ← applyStoredType compactInfo.type geometry
      let (value,type) ← forallBoundedTelescope compactTy (some 3) fun xs pair => do
        unless xs.size==3 && pair.isAppOfArity ``And 2 do
          throwError "Expected actual T3, its left-inverse law, and fixed parameter"
        let cp := mkAppN compactConst (geometry ++ xs)
        let kc := mkAppN (mkConst ``And.right) #[pair.getAppArgs[0]!,pair.getAppArgs[1]!,cp]
        let hs := mkAppN spinConst (geometry ++ #[xs[2]!])
        let proof ← forallBoundedTelescope pair.getAppArgs[1]! (some 5) fun bounds conclusion => do
          unless bounds.size==5 && conclusion.isAppOfArity ``IsCompact 3 do
            throwError "Expected the literal uniform-bounds compactness theorem"
          forallBoundedTelescope (← inferType bounds[4]!) (some 3) fun points estimate => do
            unless points.size==3 && estimate.isAppOfArity ``And 2 do
              throwError "Expected the actual coefficient and physical-spinor estimates"
            let hg ← inferType points[1]!
            let hf ← inferType points[2]!
            unless hg.isAppOfArity ``Eq 3 && hf.isAppOfArity ``Eq 3 do
              throwError "Expected the original SW fiber equations"
            let coeff := estimate.getAppArgs[0]!.getAppArgs[2]!
            let phys := estimate.getAppArgs[1]!.getAppArgs[2]!
            unless coeff.isAppOfArity ``Norm.norm 3 && phys.isAppOfArity ``Norm.norm 3 do
              throwError "Expected the literal original coefficient and physical L2 norms"
            let ca := coeff.getAppArgs
            let pa := phys.getAppArgs
            let X ← inferType points[0]!
            let F := hg.getAppArgs[0]!
            let Z := hf.getAppArgs[0]!
            let A := ca[0]!
            let V := pa[0]!
            let actualG ← mkLambdaFVars #[points[0]!] hg.getAppArgs[1]!
            let actualF ← mkLambdaFVars #[points[0]!] hf.getAppArgs[1]!
            let coefficient ← mkLambdaFVars #[points[0]!] ca[2]!
            let physical ← mkLambdaFVars #[points[0]!] pa[2]!
            return mkAppN (mkConst ``compactness_of_proved_physical_bound
              [← getDecLevel X,← getDecLevel F,← getDecLevel Z,
                ← getDecLevel A,← getDecLevel V])
              #[X,F,Z,A,V,conclusion.getAppArgs[1]!,ca[1]!,pa[1]!,
                actualG,actualF,hg.getAppArgs[2]!,xs[2]!,
                coefficient,physical,kc,hs]
        return (← mkLambdaFVars xs proof, ← mkForallFVars xs (← inferType proof))
      return (← mkLambdaFVars geometry value, ← mkForallFVars geometry type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Coefficient-only specialization is not a closed kernel theorem"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl { name, levelParams := spin.levelParams, type, value })

/- Actual SW fixed-parameter solution compactness needs only the genuine T3
left inverse and a uniform original coefficient-H4 bound: physical-spinor L2
control is supplied by the proved nonlinear Weitzenbock estimate. -/
derive_coefficient_only_compactness positive_solution_compactness_of_hodge_left_inverse_and_coefficient_bound
end IndexTheory.Index.SWCoefficientBoundCompactness4
#lint- only unusedArguments simpNF synTaut
