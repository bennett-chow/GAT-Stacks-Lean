import IndexTheory.Index.PhaseKernelFixedModel
import Mathlib.Tactic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.PhaseSelfKernelDimension
open Set Topology UniversalPhaseSplit4 UniversalPhaseSlice4

private theorem extract_dimension {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : X →L[ℝ] Y} {i k : ℤ}
    {P : ∀ R : Y →L[ℝ] X, L.comp R=ContinuousLinearMap.id ℝ Y → Prop}
    (h : ∃ R : Y →L[ℝ] X, ∃ hR : L.comp R=ContinuousLinearMap.id ℝ Y,
      FiniteDimensional ℝ L.ker ∧ (Module.finrank ℝ L.ker : ℤ)=i ∧ P R hR)
    (hi : i=2*k-1) :
    ∃ R : Y →L[ℝ] X, L.comp R=ContinuousLinearMap.id ℝ Y ∧
      FiniteDimensional ℝ L.ker ∧ (Module.finrank ℝ L.ker : ℤ)=2*k-1 := by
  obtain ⟨R,hR,hfin,hdim,_⟩ := h
  exact ⟨R,hR,hfin,hdim.trans hi⟩

private theorem self_at {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : P × E → F) (g : P × E → Z) (u : E) (k : ℤ)
    (H : ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      ∀ x : P × E, x ∈ phaseSliceSet f u (innerSL ℂ (u+x0.2)) →
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x) →
      let D := fderiv ℝ (fun y => (jointEquation f u (u+x0.2) y,g y)) x
      ∃ R : ((F × ℝ) × Z) →L[ℝ] P × E,
        D.comp R=ContinuousLinearMap.id ℝ ((F × ℝ) × Z) ∧
        FiniteDimensional ℝ D.ker ∧ (Module.finrank ℝ D.ker : ℤ)=2*k-1) :
    ∀ x : P × E, x ∈ UniversalCircle4.nonzeroKernel f u →
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x) →
      let D := fderiv ℝ (fun y => (jointEquation f u (u+x.2) y,g y)) x
      ∃ R : ((F × ℝ) × Z) →L[ℝ] P × E,
        D.comp R=ContinuousLinearMap.id ℝ ((F × ℝ) × Z) ∧
        FiniteDimensional ℝ D.ker ∧ (Module.finrank ℝ D.ker : ℤ)=2*k-1 := by
  intro x hx hr
  exact H x hx x ⟨hx.1,inner_self_im (𝕜:=ℂ) _,(re_inner_self_pos (𝕜:=ℂ)).mpr hx.2⟩ hr

/- Extract actual right inverses and finite dimensions from the accepted chart
producer, then choose the SAME point's physical self-phase. No dimension or
regularity statement is postulated in this ordinary kernel proof. -/
open Lean Meta Elab Command in
elab "derive_self_phase_dimensions " target:ident : command => do
  liftTermElabM do
    let producer ← getConstInfo ``PhaseKernelFixedModel.regular_phase_fiber_charts_with_fixed_models
    let levels := producer.levelParams.map Level.param
    let (value,type) ← forallBoundedTelescope producer.type (some 26) fun d familyType => do
      unless d.size==26 do throwError "Expected exact original geometry, phase producers and same reference index"
      let family ← forallTelescopeReducing familyType fun xs result => do
        unless xs.size==5 && result.isAppOfArity ``And 2 do throwError "Expected actual regular phase point"
        let proof := mkAppN (mkConst producer.name levels) (d ++ xs)
        let p := result.getAppArgs
        let mt := p[1]!
        unless mt.isAppOfArity ``And 2 do throwError "Expected actual chart and model"
        let more := mkAppN (mkConst ``And.right) #[p[0]!,mt,proof]
        let m := mt.getAppArgs
        let chart := mkAppN (mkConst ``And.left) #[m[0]!,m[1]!,more]
        let rest := mkAppN (mkConst ``And.right) #[m[0]!,m[1]!,more]
        unless m[1]!.isAppOfArity ``And 2 do throwError "Expected exact reference phase index"
        let t := m[1]!.getAppArgs
        let index := mkAppN (mkConst ``And.left) #[t[0]!,t[1]!,rest]
        let joined ← mkAppM ``extract_dimension #[chart,index]
        mkLambdaFVars xs joined
      let joined ← mkAppM ``self_at #[d[15]!,d[16]!,d[18]!,d[24]!,family]
      return (← mkLambdaFVars d joined,← mkForallFVars d (← inferType joined))
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Self-phase producer is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams:=producer.levelParams,type,value})

derive_self_phase_dimensions self_phase_kernel_dimensions
end IndexTheory.Index.PhaseSelfKernelDimension
#lint- only unusedArguments simpNF synTaut
