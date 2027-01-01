import IndexTheory.Index.RegularAmbientQuotientSmooth
import IndexTheory.Index.PhysicalAmbientSmoothLine
import IndexTheory.Index.OriginalIrreducibleManifold
import IndexTheory.Index.IrreducibleAtlasRepresentatives
import IndexTheory.Index.PhaseFixedModelData
import IndexTheory.Index.PhaseChartDataCompatibility
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.PhaseRegularAmbientEmbedding
open Set Topology UniversalPhaseSlice4 IrreducibleQuotientManifold
open scoped ContDiff Manifold

/-- Actual full ambient atlas, smooth line and smooth original regular-locus
embedding, with all choices tied to the supplied original regular atlas. -/
def Data {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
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
  let N := NonzeroPhysicalConfiguration.configuration (A := P) u
  let aN := NonzeroPhysicalConfiguration.action (A := P) u
  let := aN
  let hcN := RetainedPhysicalQuotient.continuous_actual_action N u aN
    (NonzeroPhysicalConfiguration.action_formula u)
  ∃ (l₀ : E →L[ℂ] ℂ) (h₀ : Nonempty N → l₀≠0)
    (wN : ∀ q : UniversalCircleQuotient4.orbitQuotient aN,
      PhysicalAmbientQuotientManifold.Witness N u (NonzeroPhysicalConfiguration.invariant u)
        hcN (NonzeroPhysicalConfiguration.action_formula u)
        (NonzeroPhysicalConfiguration.isOpen_configuration u) q),
  let := PhysicalAmbientQuotientManifold.chartedSpace N u
    (NonzeroPhysicalConfiguration.invariant u) hcN (NonzeroPhysicalConfiguration.action_formula u)
    (NonzeroPhysicalConfiguration.isOpen_configuration u) l₀ h₀ wN
  let hc := RetainedPhysicalQuotient.continuous_actual_action S u act ha
  let := chartedSpace act hc k w
  IsManifold 𝓘(ℝ,(RegularPhaseSlice.phaseFunctional (A := P) l₀).ker) ∞
    (UniversalCircleQuotient4.orbitQuotient aN) ∧
  PhysicalAmbientSmoothLine.SmoothLine N u (NonzeroPhysicalConfiguration.invariant u) hcN
    (NonzeroPhysicalConfiguration.action_formula u) (NonzeroPhysicalConfiguration.isOpen_configuration u)
    (fun x => x.property) l₀ h₀ wN ∧
  IsEmbedding (fun q : openLocus (u := u) act hc => RegularAmbientQuotientMap.map S u hS ha q) ∧
  ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))
    𝓘(ℝ,(RegularPhaseSlice.phaseFunctional (A := P) l₀).ker) ∞
    (fun q : openLocus (u := u) act hc => RegularAmbientQuotientMap.map S u hS ha q)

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

/-- Actual regular-point phase data construct the full ambient atlas and line
and the smooth embedding of the original regular locus. Regularity is retained. -/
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
      Data hS (fun _ _ => rfl) k w := by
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
  refine ⟨w,?_⟩
  let N := NonzeroPhysicalConfiguration.configuration (A := P) u
  let aN := NonzeroPhysicalConfiguration.action (A := P) u
  let := aN
  let hcN := RetainedPhysicalQuotient.continuous_actual_action N u aN
    (NonzeroPhysicalConfiguration.action_formula u)
  obtain ⟨l₀,h₀,wN,hm,hl⟩ := PhysicalAmbientSmoothLine.exists_manifold_and_line N u
    (NonzeroPhysicalConfiguration.invariant u) hcN (NonzeroPhysicalConfiguration.action_formula u)
    (NonzeroPhysicalConfiguration.isOpen_configuration u) (fun x => x.property)
  exact ⟨l₀,h₀,wN,hm,hl,RegularAmbientQuotientMap.isEmbedding_map _ u hS (fun _ _ => rfl),
    RegularAmbientQuotientSmooth.contMDiff_map hS (fun _ _ => rfl) k w l₀ h₀ wN⟩

/- Project the constructed fixed-model Data before substitution of the actual
large Sobolev carrier dictionaries. The final declaration is an ordinary closed
kernel theorem, consuming the actual producer rather than assuming an atlas. -/
open Lean Meta Elab Command in
elab "derive_phase_regular_ambient_embedding " target:ident : command => do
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
      throwError "Generic regular ambient embedding theorem is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := producer.levelParams,type,value})

derive_phase_regular_ambient_embedding regular_ambient_smooth_embedding
end IndexTheory.Index.PhaseRegularAmbientEmbedding
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
#check @IndexTheory.Index.PhaseRegularAmbientEmbedding.regular_ambient_smooth_embedding
#print axioms IndexTheory.Index.PhaseRegularAmbientEmbedding.regular_ambient_smooth_embedding
#lint- only unusedArguments simpNF synTaut
