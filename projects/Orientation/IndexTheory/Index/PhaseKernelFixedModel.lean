import IndexTheory.Index.FixedFiniteDimensionalModel
import IndexTheory.Index.PhaseRegularFiberCharts
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.PhaseKernelFixedModel
open Set Topology
open scoped ContDiff

/-- Append fixed-model coordinates to the SAME actual chart package. The model
size is forced by the genuine Dirac reference-index equality and the actual
phase derivative's dimension, not a free numerical index assumption. -/
private theorem add_model
    {X Y E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : X →L[ℝ] Y} {D : E →L[ℂ] F} {i k : ℤ}
    (hi : i=2*D.toLinearMap.index-1) (hk : D.toLinearMap.index=k)
    {P : ∀ R : Y →L[ℝ] X, L.comp R=ContinuousLinearMap.id ℝ Y → Prop}
    (hchart : ∃ R : Y →L[ℝ] X, ∃ hR : L.comp R=ContinuousLinearMap.id ℝ Y,
      FiniteDimensional ℝ L.ker ∧ (Module.finrank ℝ L.ker : ℤ)=i ∧ P R hR) :
    (∃ R : Y →L[ℝ] X, ∃ hR : L.comp R=ContinuousLinearMap.id ℝ Y,
      FiniteDimensional ℝ L.ker ∧ (Module.finrank ℝ L.ker : ℤ)=i ∧ P R hR) ∧
      i=2*k-1 ∧
      Nonempty (L.ker ≃L[ℝ] EuclideanSpace ℝ (Fin (2*k-1).toNat)) := by
  refine ⟨hchart,by rw [hi,hk],?_⟩
  obtain ⟨R,hR,hfinite,hdim,_⟩ := hchart
  let := hfinite
  have he : (Module.finrank ℝ L.ker : ℤ)=2*k-1 := by rw [hdim,hi,hk]
  exact ⟨FixedFiniteDimensionalModel.coordinatesOfIndex k he⟩

/- Work in the generic small carrier dictionaries first. At each actual phase
point, retain the original full chart package and append coordinates on its
literal paired-derivative kernel. The only added input is index constancy of the
same displayed complex Dirac family. -/
open Lean Meta Elab Command in
elab "derive_fixed_phase_models " target:ident : command => do
  liftTermElabM do
    let producer ← getConstInfo ``PhaseRegularFiberCharts.regular_phase_fiber_charts
    let levels := producer.levelParams.map Level.param
    let (value,type) ← forallBoundedTelescope producer.type (some 24) fun d familyType => do
      unless d.size==24 do throwError "Expected exact phase-chart geometry prefix"
      withLocalDeclD `referenceIndex (mkConst ``Int) fun k => do
       let constantType ← withLocalDeclD `p d[0]! fun p => do
         let op := mkApp d[17]! p
         let linear ← mkAppM ``ContinuousLinearMap.toLinearMap #[op]
         let idx ← mkAppM ``LinearMap.index #[linear]
         mkForallFVars #[p] (← mkEq idx k)
       withLocalDeclD `constantIndex constantType fun hc => do
        let (value,type) ← forallTelescopeReducing familyType fun xs result => do
          unless xs.size==5 && result.isAppOfArity ``And 2 do
            throwError "Expected original phase point and regular chart package"
          let proof := mkAppN (mkConst producer.name levels) (d ++ xs)
          let parts := result.getAppArgs
          let ip := mkAppN (mkConst ``And.left) #[parts[0]!,parts[1]!,proof]
          let cp := mkAppN (mkConst ``And.right) #[parts[0]!,parts[1]!,proof]
          let it := parts[0]!.getAppArgs
          unless parts[0]!.isAppOfArity ``And 2 && it[1]!.isAppOfArity ``And 2 do
            throwError "Expected actual phase Fredholm/index/surjectivity data"
          let tail := mkAppN (mkConst ``And.right) #[it[0]!,it[1]!,ip]
          let tt := it[1]!.getAppArgs
          let indexProof := mkAppN (mkConst ``And.left) #[tt[0]!,tt[1]!,tail]
          let constantAt := mkApp hc (mkProj ``Prod 0 xs[2]!)
          let withModel ← mkAppM ``add_model #[indexProof,constantAt,cp]
          let mt ← inferType withModel
          let value := mkAppN (mkConst ``And.intro) #[parts[0]!,mt,ip,withModel]
          let type := mkAppN (mkConst ``And) #[parts[0]!,mt]
          return (← mkLambdaFVars xs value,← mkForallFVars xs type)
        return (← mkLambdaFVars (d ++ #[k,hc]) value,
          ← mkForallFVars (d ++ #[k,hc]) type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Fixed-model phase construction is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := producer.levelParams,type,value})

derive_fixed_phase_models regular_phase_fiber_charts_with_fixed_models
end IndexTheory.Index.PhaseKernelFixedModel
#lint- only unusedArguments simpNF synTaut
