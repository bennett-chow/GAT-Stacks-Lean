import IndexTheory.Index.PhaseIrreducibleManifold
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.IrreducibleManifoldSelection
open Set Topology

private theorem select_manifolds {Z : Type*} [TopologicalSpace Z]
    (R1 R2 C1 C2 : Z → Prop)
    (h : ∀ W : Set Z, IsOpen W → W.Nonempty → ∃ η ∈ W, R1 η ∧ R2 η)
    (h1 : ∀ η, R1 η → C1 η) (h2 : ∀ η, R2 η → C2 η) :
    ∀ W : Set Z, IsOpen W → W.Nonempty →
      ∃ η ∈ W, (R1 η ∧ R2 η) ∧ C1 η ∧ C2 η := by
  intro W ho hn
  obtain ⟨η,hW,hR1,hR2⟩ := h W ho hn
  exact ⟨η,hW,⟨hR1,hR2⟩,h1 η hR1,h2 η hR2⟩

/- Select one parameter for the two already constructed original quotient
manifolds. The generic logic is checked before the large actual carriers are
substituted, and no extra regular-value or manifold premise survives. -/
open Lean Meta Elab Command in
elab "derive_common_irreducible_manifolds " target:ident : command => do
  liftTermElabM do
    let producer ← getConstInfo ``PhaseIrreducibleManifold.regular_irreducible_manifold
    let select ← getConstInfo ``select_manifolds
    let (value,type) ← forallBoundedTelescope producer.type (some 28) fun d familyType1 => do
      unless d.size==28 do throwError "Expected unchanged phase and invariant-fiber prefix"
      withLocalDeclD `g₂ (← inferType d[16]!) fun g2 => do
       withLocalDeclD `hinv₂ ((← inferType d[27]!).replaceFVar d[16]! g2) fun hinv2 => do
        let familyType2 := (familyType1.replaceFVar d[16]! g2).replaceFVar d[27]! hinv2
        withLocalDeclD `manifolds₁ familyType1 fun h1 => do
         withLocalDeclD `manifolds₂ familyType2 fun h2 => do
          let predicates := fun (ft : Expr) =>
            forallBoundedTelescope ft (some 2) fun xs result => do
              unless xs.size==2 do throwError "Expected actual parameter and regularity premise"
              return (← mkLambdaFVars xs[:1] (← inferType xs[1]!),← mkLambdaFVars xs[:1] result)
          let (r1,c1) ← predicates familyType1
          let (r2,c2) ← predicates familyType2
          let uz ← getDecLevel d[3]!
          let top ← synthInstance (mkApp (mkConst ``TopologicalSpace [uz]) d[3]!)
          let firstSupplied := #[d[3]!,top,r1,r2,c1,c2]
          let mut rest := select.type.instantiateLevelParams select.levelParams [uz]
          for a in firstSupplied do
            unless rest.isForall do throwError "Expected selection prefix"
            rest := rest.bindingBody!.instantiate1 a
          unless rest.isForall do throwError "Expected actual common-Sard premise"
          withLocalDeclD `selection rest.bindingDomain! fun hs => do
            let supplied := firstSupplied ++ #[hs,h1,h2]
            let app := mkAppN (mkConst select.name [uz]) supplied
            let all := d.extract 0 9 ++ d.extract 10 19 ++ #[d[24]!,d[26]!,d[27]!,g2,hinv2,h1,h2,hs]
            return (← mkLambdaFVars all app,← mkForallFVars all (← inferType app))
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Generic common irreducible manifold theorem is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := producer.levelParams,type,value})

derive_common_irreducible_manifolds common_regular_parameters_with_irreducible_manifolds
end IndexTheory.Index.IrreducibleManifoldSelection
#lint- only unusedArguments simpNF synTaut
