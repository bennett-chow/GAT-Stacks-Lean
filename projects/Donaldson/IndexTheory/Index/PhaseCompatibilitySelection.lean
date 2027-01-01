import IndexTheory.Index.PhaseChartDataCompatibility
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.PhaseCompatibilitySelection
open Set Topology UniversalPhaseSlice4 LevelSetFredholmCriticalValues
private theorem phase_regular_at {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : P × E → F) (g : P × E → Z) (u ψ : E) (η : Z)
    (hη : ∀ x : P × E, u+x.2≠0 → f x=0 → g x=η →
      Function.Surjective (restrictedDerivative f g x))
    (x : P × E) (hx : x ∈ phaseSliceSet f u (innerSL ℂ ψ)) (hlevel : g x=η) :
    Function.Surjective (restrictedDerivative f g x) := by
  apply hη x ?_ hx.1 hlevel
  intro he
  have hp := hx.2.2
  rw [he,map_zero] at hp
  exact (lt_irrefl 0) hp

private theorem on_regular_fiber {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : P × E → F) (g : P × E → Z) (u : E)
    (C : ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      ∀ x : P × E, x ∈ phaseSliceSet f u (innerSL ℂ (u+x0.2)) →
      ∀ y0 : P × E, y0 ∈ UniversalCircle4.nonzeroKernel f u →
      ∀ y : P × E, y ∈ phaseSliceSet f u (innerSL ℂ (u+y0.2)) →
      ∀ η : Z, g x=η → g y=η → Prop)
    (hC : ∀ x0 hx0 x hx,
      Function.Surjective (restrictedDerivative f g x) →
      ∀ y0 hy0 y hy, Function.Surjective (restrictedDerivative f g y) →
      ∀ η hxe hye, C x0 hx0 x hx y0 hy0 y hy η hxe hye)
    (η : Z)
    (hη : ∀ x : P × E, u+x.2≠0 → f x=0 → g x=η →
      Function.Surjective (restrictedDerivative f g x)) :
    ∀ x0 hx0 x hx y0 hy0 y hy hxe hye, C x0 hx0 x hx y0 hy0 y hy η hxe hye := by
  intro x0 hx0 x hx y0 hy0 y hy hxe hye
  exact hC x0 hx0 x hx (phase_regular_at f g u (u+x0.2) η hη x hx hxe)
    y0 hy0 y hy (phase_regular_at f g u (u+y0.2) η hη y hy hye) η hxe hye

private theorem select_with_charts {Z : Type*} [TopologicalSpace Z]
    (R1 R2 C1 C2 : Z → Prop)
    (h : ∀ W : Set Z, IsOpen W → W.Nonempty → ∃ η ∈ W, R1 η ∧ R2 η)
    (h1 : ∀ η, R1 η → C1 η) (h2 : ∀ η, R2 η → C2 η) :
    ∀ W : Set Z, IsOpen W → W.Nonempty →
      ∃ η ∈ W, (R1 η ∧ R2 η) ∧ C1 η ∧ C2 η := by
  intro W ho hn
  obtain ⟨η,hW,hR1,hR2⟩ := h W ho hn
  exact ⟨η,hW,⟨hR1,hR2⟩,h1 η hR1,h2 η hR2⟩


/- Construct the regular-value consumer in generic small carriers first.
The later actual application substitutes the original dictionaries only once. -/
open Lean Meta Elab Command in
elab "derive_generic_common_compatible_charts " target:ident : command => do
  liftTermElabM do
    let producer ← getConstInfo ``PhaseChartDataCompatibility.regular_charts_with_compatible_changes
    let helper ← getConstInfo ``on_regular_fiber
    let select ← getConstInfo ``select_with_charts
    let levels := producer.levelParams.map Level.param
    let (value,type) ← forallBoundedTelescope producer.type (some 26) fun d chartType1 => do
      unless d.size==26 do throwError "Expected exact generic chart firstSupplied"
      withLocalDeclD `g₂ (← inferType d[16]!) fun g2 => do
       withLocalDeclD `hg₂ ((← inferType d[21]!).replaceFVar d[16]! g2) fun hg2 => do
        withLocalDeclD `hi₂ ((← inferType d[23]!).replaceFVar d[16]! g2) fun hi2 => do
         withLocalDeclD `hinv₂ ((← inferType d[25]!).replaceFVar d[16]! g2) fun hinv2 => do
          let d2 := ((d.set! 16 g2).set! 21 hg2 |>.set! 23 hi2).set! 25 hinv2
          let chartType2 := (((chartType1.replaceFVar d[16]! g2).replaceFVar d[21]! hg2).replaceFVar d[23]! hi2).replaceFVar d[25]! hinv2
          withLocalDeclD `charts₁ chartType1 fun h1 => do
           withLocalDeclD `charts₂ chartType2 fun h2 => do
            let applyOne := fun (ds : Array Expr) (hc ct : Expr) => do
             let family ← forallBoundedTelescope ct (some 13) fun xs result => do
               unless xs.size==13 do throwError "Expected exact generic chart telescope"
               if result.containsFVar xs[4]!.fvarId! || result.containsFVar xs[9]!.fvarId! then throwError "Chart conclusion depends on regularity proof"
               mkLambdaFVars (xs.extract 0 4 ++ xs.extract 5 9 ++ xs.extract 10 13) result
             let supplied := #[ds[0]!,ds[1]!,ds[2]!,ds[3]!,ds[4]!,ds[5]!,ds[6]!,ds[7]!,ds[8]!,
               ds[10]!,ds[12]!,ds[13]!,ds[14]!,ds[15]!,ds[16]!,ds[18]!,family,hc]
             let mut remaining := helper.type.instantiateLevelParams helper.levelParams levels
             for a in supplied do
               unless remaining.isForall do throwError "Expected generic regular-fiber helper firstSupplied"
               remaining := remaining.bindingBody!.instantiate1 a
             let proof := mkAppN (mkConst helper.name levels) supplied
             forallBoundedTelescope remaining (some 2) fun xs result => do
               unless xs.size==2 do throwError "Expected parameter and regular-value hypothesis"
               let R ← mkLambdaFVars xs[:1] (← inferType xs[1]!)
               let C ← mkLambdaFVars xs[:1] result
               return (proof,R,C)
            let (p1,r1,c1) ← applyOne d h1 chartType1
            let (p2,r2,c2) ← applyOne d2 h2 chartType2
            let uz ← getDecLevel d[3]!
            let top ← synthInstance (mkApp (mkConst ``TopologicalSpace [uz]) d[3]!)
            let firstSupplied := #[d[3]!,top,r1,r2,c1,c2]
            let mut rest := select.type.instantiateLevelParams select.levelParams [uz]
            for a in firstSupplied do
              unless rest.isForall do throwError "Expected common selection firstSupplied"
              rest := rest.bindingBody!.instantiate1 a
            unless rest.isForall do throwError "Expected actual common-selection hypothesis"
            withLocalDeclD `selection rest.bindingDomain! fun hs => do
              let supplied := firstSupplied ++ #[hs,p1,p2]
              let mut resultType := select.type.instantiateLevelParams select.levelParams [uz]
              for a in supplied do
                unless resultType.isForall do throwError "Expected final generic selection binder"
                resultType := resultType.bindingBody!.instantiate1 a
              let all := d.extract 0 19 ++ #[d[24]!,d[25]!,g2,hinv2,h1,h2,hs]
              return (← mkLambdaFVars all (mkAppN (mkConst select.name [uz]) supplied),
                ← mkForallFVars all resultType)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Generic common regular-fiber construction is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl { name, levelParams := producer.levelParams, type, value })

derive_generic_common_compatible_charts common_regular_parameters_with_compatible_phase_charts
end IndexTheory.Index.PhaseCompatibilitySelection
#lint- only unusedArguments simpNF synTaut
