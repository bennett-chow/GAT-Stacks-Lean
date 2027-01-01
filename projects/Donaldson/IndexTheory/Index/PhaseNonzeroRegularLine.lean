import IndexTheory.Index.NonzeroRegularLineSmooth
import IndexTheory.Index.OriginalIrreducibleManifold
import IndexTheory.Index.IrreducibleAtlasRepresentatives
import IndexTheory.Index.PhaseFixedModelData
import IndexTheory.Index.PhaseChartDataCompatibility
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.PhaseNonzeroRegularLine
open Set Topology UniversalPhaseSlice4 IrreducibleQuotientManifold
open scoped ContDiff Manifold

/-- The smooth bundle predicate on the exact physical nonzero associated line,
with its original topology and the transported original regular atlas. -/
def SmoothLine {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : P × E → F} {g : P × E → Z} {u : E} {η : Z}
    [act : MulAction Circle (RegularFiberQuotientPatch.equationFiber f g η)]
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ RegularFiberQuotientPatch.equationFiber f g η ↔
      x ∈ RegularFiberQuotientPatch.equationFiber f g η)
    (ha : ∀ (z : Circle) (x : RegularFiberQuotientPatch.equationFiber f g η),
      (z • x).val=UniversalCircle4.shiftCircle u z x.val)
    (k : ℤ) (w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q) : Prop :=
  let S := RegularFiberQuotientPatch.equationFiber f g η
  let T := PhysicalNonzeroOrbitLocus.nonzero S u
  let aT := PhysicalNonzeroOrbitLocus.action S u hS
  let := aT
  let := RetainedPhysicalQuotient.continuous_actual_action T u aT (fun _ _ => rfl)
  let hc := RetainedPhysicalQuotient.continuous_actual_action S u act ha
  let e : OrbitPrincipalFiber.QuotientBase (X := T) ≃ₜ openLocus (u := u) act hc :=
    PhysicalNonzeroOrbitLocus.quotientHomeomorph S u hS ha
  let := NativeAtlasTransport.chartedSpace (chartedSpace act hc k w) e.symm
  let coordinate := PhysicalPrincipalBundle.coordinate T u
  let heq := PhysicalPrincipalBundle.coordinate_equivariant T u (fun _ _ => rfl)
  let hcover := PhysicalPrincipalBundle.coordinate_cover T u (fun x => x.property.2)
  let := CircleCoordinateBundle.freeAction coordinate heq hcover
  let := CircleCoordinateBundle.fiberBundle coordinate heq hcover
  let := CircleCoordinateBundle.principalBundle coordinate heq hcover
  let := fun q => RealComplexBundleRestrict.realModule (OrbitAssociatedLine.Line (X:=T) 1) q
  let := fun q => RealComplexBundleRestrict.realTower (OrbitAssociatedLine.Line (X:=T) 1) q
  let := RealComplexBundleRestrict.realVectorBundle (OrbitAssociatedLine.Line (X:=T) 1)
  ContMDiffVectorBundle ∞ ℂ (OrbitAssociatedLine.Line (X:=T) 1)
    𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))

private theorem forget_wrappers {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : P × E → F} {g : P × E → Z} {u ψ : E} {x : P × E} {k : ℤ}
    (C : ∀ _ : PositivePhaseChartData.Data f g u ψ x,
      ((fderiv ℝ g x).comp (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ) x).ker.subtypeL).toLinearMap.index=2*k-1 → Prop)
    (h : ∃ A : PositivePhaseChartData.Data f g u ψ x,
      ∃ hi : ((fderiv ℝ g x).comp (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ) x).ker.subtypeL).toLinearMap.index=2*k-1, C A hi) :
    Nonempty (PositivePhaseChartData.Data f g u ψ x) ∧
      ((fderiv ℝ g x).comp (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u ψ) x).ker.subtypeL).toLinearMap.index=2*k-1 := by
  obtain ⟨A,hi,_⟩ := h
  exact ⟨⟨A⟩,hi⟩

/-- Actual regular-point phase data construct the smooth weight-one line on
the literal physical nonzero original equation quotient. Regularity is retained. -/
private theorem from_regular_family {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : P × E → F) (g : P × E → Z) (D : P → E →L[ℂ] F) (u : E) (k : ℤ)
    (hG : f=fun x => D x.1 (u+x.2))
    (hinv : ∀ (z : Circle) x, g (UniversalCircle4.shiftCircle u z x)=g x)
    (h : ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      ∀ x : P × E, x ∈ phaseSliceSet f u (innerSL ℂ (u+x0.2)) →
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x) →
      Nonempty (PositivePhaseChartData.Data f g u (u+x0.2) x) ∧
        ((fderiv ℝ g x).comp
          (fderiv ℝ (UniversalPhaseSplit4.jointEquation f u (u+x0.2)) x).ker.subtypeL).toLinearMap.index=2*k-1)
    (η : Z)
    (hη : ∀ x : P × E, u+x.2≠0 → f x=0 → g x=η →
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x)) :
    let hS := PhaseChartDataCompatibility.physical_joint_fiber_invariant f g D u hG hinv η
    let act := RegularFiberQuotientChart.physicalAction f g u η hS
    ∃ w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q,
      SmoothLine hS (fun _ _ => rfl) k w := by
  let hS := PhaseChartDataCompatibility.physical_joint_fiber_invariant f g D u hG hinv η
  let act := RegularFiberQuotientChart.physicalAction f g u η hS
  let hc := RegularFiberQuotientChart.physicalAction_continuous f g u η hS
  have hData : PointData f g u η k := by
    intro x hx
    exact h x.val ⟨x.property.1,hx⟩ x.val
      (OriginalIrreducibleManifold.self_phase x.property.1 hx)
      (hη x.val hx x.property.1 x.property.2)
  let w := fun q => Classical.choice (nonempty_witness hS act hc
    (fun _ _ => rfl) k hData q)
  exact ⟨w, NonzeroRegularLineSmooth.smoothLine hS (fun _ _ => rfl) k w⟩

/- Project the constructed fixed-model Data before substitution of the actual
large Sobolev carrier dictionaries. The final declaration is an ordinary closed
kernel theorem, consuming the actual producer rather than assuming an atlas. -/
open Lean Meta Elab Command in
elab "derive_phase_nonzero_regular_line " target:ident : command => do
  liftTermElabM do
    let producer ← getConstInfo ``PhaseFixedModelData.regular_phase_fixed_model_data
    let helper ← getConstInfo ``from_regular_family
    let levels := producer.levelParams.map Level.param
    let (value,type) ← forallBoundedTelescope producer.type (some 26) fun d familyType => do
      unless d.size==26 do throwError "Expected exact original phase and fixed-index prefix"
      let family ← forallTelescopeReducing familyType fun xs result => do
        unless xs.size==5 && result.isAppOfArity ``And 2 do
          throwError "Expected actual regular-point Data package"
        let proof := mkAppN (mkConst producer.name levels) (d ++ xs)
        let p := result.getAppArgs
        let hd := mkAppN (mkConst ``And.right) #[p[0]!,p[1]!,proof]
        let ht ← whnf (← inferType hd)
        unless ht.isAppOfArity ``Exists 2 do throwError "Expected constructed Data witness"
        let C ← lambdaTelescope ht.getAppArgs[1]! fun as tail => do
          unless as.size==1 && tail.isAppOfArity ``Exists 2 do
            throwError "Expected exact fixed-index witness"
          mkLambdaFVars as tail.getAppArgs[1]!
        let forget ← mkAppM ``forget_wrappers #[C,hd]
        let forget ← instantiateMVars forget
        unless !forget.hasMVar do throwError "Unresolved Data projection"
        mkLambdaFVars xs forget
      let supplied := d.extract 0 19 ++ d.extract 24 25
      let mut remaining := helper.type.instantiateLevelParams helper.levelParams levels
      for a in supplied do
        unless remaining.isForall do throwError "Expected generic manifold prefix"
        remaining := remaining.bindingBody!.instantiate1 a
      forallBoundedTelescope remaining (some 2) fun invs _ => do
        unless invs.size==2 do throwError "Expected literal Dirac formula and curvature invariance"
        let app := mkAppN (mkConst helper.name levels) (supplied ++ invs ++ #[family])
        let all := d ++ invs
        return (← mkLambdaFVars all app,← mkForallFVars all (← inferType app))
    unless !value.hasMVar && !type.hasMVar && !value.hasFVar && !type.hasFVar do
      throwError "Generic nonzero regular line theorem is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := producer.levelParams,type,value})

derive_phase_nonzero_regular_line regular_nonzero_smooth_line
end IndexTheory.Index.PhaseNonzeroRegularLine
#lint- only unusedArguments simpNF synTaut
