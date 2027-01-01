import IndexTheory.Index.PhaseKernelFixedModel
import IndexTheory.Index.PositivePhaseFixedModel
import IndexTheory.Index.PhaseChartDataFromRegular
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.PhaseFixedModelData
open Set Topology PositivePhaseChartData UniversalPhaseSlice4 SplitSubmersionLevelSet
open scoped ContDiff

/-- The actual fixed-index equality equips a constructed chart with the proved
Euclidean fiber homeomorphism, smooth phase transitions, exact representatives
and cocycle. No quotient manifold is an input to this construction. -/
private theorem index_at_reference {i j k : ℤ} (h : i=2*j-1) (hc : j=k) : i=2*k-1 := by
  rw [h,hc]

private theorem attach_data
    {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E} (k : ℤ)
    (hi : ((fderiv ℝ g a).comp
      (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ) a).ker.subtypeL).toLinearMap.index=2*k-1)
    (h : Nonempty (Data f g u ψ a)) :
    ∃ A : Data f g u ψ a,
      ∃ hindex : ((fderiv ℝ g a).comp
        (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ) a).ker.subtypeL).toLinearMap.index=2*k-1,
      IsOpen (PositivePhaseFixedModel.domain A k hindex (g a)) ∧
      Nonempty ({x : P × E // x ∈ A.chart.source ∧
        x ∈ phaseSliceSet f u (innerSL ℂ ψ) ∧ g x=g a} ≃ₜ
          PositivePhaseFixedModel.domain A k hindex (g a)) ∧
      ∀ (ψ₂ : E) (a₂ : P × E) (B : Data f g u ψ₂ a₂)
        (hB : ((fderiv ℝ g a₂).comp
          (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₂) a₂).ker.subtypeL).toLinearMap.index=2*k-1)
        (η : Z) (hS : ∀ z x, (f (UniversalCircle4.shiftCircle u z x)=0 ∧
          g (UniversalCircle4.shiftCircle u z x)=η) ↔ (f x=0 ∧ g x=η)),
        let t := PositivePhaseFixedModel.coordinateChange A B k hindex hB η hS
        ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
        (∀ v ∈ t.source,
          parametrization B.chart ((0,0),η) ((PositivePhaseFixedModel.coordinates B k hB).symm (t v))=
            PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂)
              (parametrization A.chart ((0,0),η) ((PositivePhaseFixedModel.coordinates A k hindex).symm v))) ∧
        ∀ (ψ₃ : E) (a₃ : P × E) (C : Data f g u ψ₃ a₃)
          (hC : ((fderiv ℝ g a₃).comp
            (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ₃) a₃).ker.subtypeL).toLinearMap.index=2*k-1),
          ∀ v ∈ t.source,
            PositivePhaseFixedModel.coordinateChange B C k hB hC η hS (t v)=
              PositivePhaseFixedModel.coordinateChange A C k hindex hC η hS v := by
  obtain ⟨A⟩ := h
  refine ⟨A,hi,PositivePhaseFixedModel.isOpen_domain A k hi (g a),
    ⟨PositivePhaseFixedModel.fiberHomeomorph A k hi (g a)⟩,?_⟩
  intro ψ₂ a₂ B hB η hS
  have hs := PositivePhaseFixedModel.coordinateChange_smooth A B k hi hB η hS
  refine ⟨hs.1,hs.2,?_,?_⟩
  · intro v hv
    exact PositivePhaseFixedModel.coordinateChange_representative A B k hi hB η hS hv
  · intro ψ₃ a₃ C hC v hv
    exact PositivePhaseFixedModel.coordinateChange_cocycle A B C k hi hB hC η hS hv

/- First form the join in the generic original carrier dictionaries. Preserve
all previous fixed-model conclusions; the constructed Data and every model
wrapper are an additional result on the same actual regular phase point. -/
open Lean Meta Elab Command in
elab "derive_fixed_model_data " target:ident : command => do
  liftTermElabM do
    let producer ← getConstInfo ``PhaseKernelFixedModel.regular_phase_fiber_charts_with_fixed_models
    let data ← getConstInfo ``PhaseChartDataFromRegular.regular_phase_chart_data
    let levels := producer.levelParams.map Level.param
    let (value,type) ← forallBoundedTelescope producer.type (some 26) fun d familyType => do
      unless d.size==26 do throwError "Expected exact fixed-model geometry and reference index"
      let (value,type) ← forallTelescopeReducing familyType fun xs result => do
        unless xs.size==5 && result.isAppOfArity ``And 2 do
          throwError "Expected exact original regular phase point"
        let proof := mkAppN (mkConst producer.name levels) (d ++ xs)
        let indexData := mkAppN d[23]! (xs.extract 0 4)
        let it ← whnf (← inferType indexData)
        let p := it.getAppArgs
        let more := mkAppN (mkConst ``And.right) #[p[0]!,p[1]!,indexData]
        let q := p[1]!.getAppArgs
        let phaseIndex := mkAppN (mkConst ``And.left) #[q[0]!,q[1]!,more]
        let constantAt := mkApp d[25]! (mkProj ``Prod 0 xs[2]!)
        let hi ← mkAppM ``index_at_reference #[phaseIndex,constantAt]
        let dataProof := mkAppN (mkConst data.name levels) (d.extract 0 24 ++ xs)
        let dt ← whnf (← inferType dataProof)
        unless dt.isAppOfArity ``And 2 do throwError "Expected actual constructed chart Data"
        let hdata := mkAppN (mkConst ``And.right) #[dt.getAppArgs[0]!,dt.getAppArgs[1]!,dataProof]
        let joined ← mkAppM ``attach_data #[d[24]!,hi,hdata]
        let jt ← inferType joined
        let value := mkAppN (mkConst ``And.intro) #[result,jt,proof,joined]
        let type := mkAppN (mkConst ``And) #[result,jt]
        return (← mkLambdaFVars xs value,← mkForallFVars xs type)
      return (← mkLambdaFVars d value,← mkForallFVars d type)
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Fixed-model actual-Data join is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := producer.levelParams,type,value})

derive_fixed_model_data regular_phase_fixed_model_data
end IndexTheory.Index.PhaseFixedModelData
#lint- only unusedArguments simpNF synTaut
