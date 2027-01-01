import IndexTheory.Index.OriginalIrreducibleManifold
import IndexTheory.Index.IrreducibleAtlasRepresentatives
import IndexTheory.Index.PhaseFixedModelData
import IndexTheory.Index.PhaseChartDataCompatibility
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
namespace IndexTheory.Index.PhaseIrreducibleManifold
open Set Topology UniversalPhaseSlice4 IrreducibleQuotientManifold
open scoped ContDiff Manifold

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

/-- Regularity of the original curvature restriction and actual phase data
construct a manifold on the entire original nonzero quotient locus. -/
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
    let hc := RegularFiberQuotientChart.physicalAction_continuous f g u η hS
    ∃ w : ∀ q : IrreducibleQuotientLocus.locus u act, Witness act k q,
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ _
        (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _
        (𝓘(ℝ,EuclideanSpace ℝ (Fin (2*k-1).toNat))) ∞ (openLocus (u := u) act hc) _
        (IrreducibleQuotientManifold.chartedSpace act hc k w) ∧
      T2Space (openLocus (u := u) act hc) ∧ LocallyCompactSpace (openLocus (u := u) act hc) ∧
      (∀ q : openLocus (u := u) act hc,
        (@chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ (openLocus (u := u) act hc) _
          (IrreducibleQuotientManifold.chartedSpace act hc k w) q).target=
          PositivePhaseFixedModel.domain (w q).data k (w q).index_eq η) ∧
      (∀ (q : openLocus (u := u) act hc)
        (v : PositivePhaseFixedModel.domain (w q).data k (w q).index_eq η),
        ((@chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _ (openLocus (u := u) act hc) _
          (IrreducibleQuotientManifold.chartedSpace act hc k w) q).symm v.val).val=
          @Quotient.mk (RegularFiberQuotientPatch.equationFiber f g η)
            (@MulAction.orbitRel Circle _ _ act)
            (RegularFiberQuotientPatch.parameterSlice (w q).data η
              ⟨(PositivePhaseFixedModel.coordinates (w q).data k (w q).index_eq).symm v.val,
                v.property⟩).val) ∧
      ∀ K : Set (openLocus (u := u) act hc), IsCompact K →
        ∃ t : Finset (openLocus (u := u) act hc),
          K ⊆ ⋃ q ∈ t, (@chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) _
            (openLocus (u := u) act hc) _ (IrreducibleQuotientManifold.chartedSpace act hc k w) q).source := by
  let hS := PhaseChartDataCompatibility.physical_joint_fiber_invariant f g D u hG hinv η
  let act := RegularFiberQuotientChart.physicalAction f g u η hS
  let hc := RegularFiberQuotientChart.physicalAction_continuous f g u η hS
  have hData : PointData f g u η k := by
    intro x hx
    exact h x.val ⟨x.property.1,hx⟩ x.val
      (OriginalIrreducibleManifold.self_phase x.property.1 hx)
      (hη x.val hx x.property.1 x.property.2)
  obtain ⟨w,hm,ht,hl⟩ := OriginalIrreducibleManifold.exists_physical_manifold hS k hData
  refine ⟨w,hm,ht,hl,?_,?_,?_⟩
  · exact fun q => IrreducibleAtlasRepresentatives.preferred_chart_target hc w q
  · exact fun q v => IrreducibleAtlasRepresentatives.preferred_chart_inverse_representative hc w q v
  · intro K hK
    let := IrreducibleQuotientManifold.chartedSpace act hc k w
    exact hK.elim_finite_subcover (fun q => (chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) q).source)
      (fun q => (chartAt (EuclideanSpace ℝ (Fin (2*k-1).toNat)) q).open_source)
      (fun q _ => mem_iUnion.mpr ⟨q,mem_chart_source (EuclideanSpace ℝ (Fin (2*k-1).toNat)) q⟩)

/- Project the constructed fixed-model Data before substitution of the actual
large Sobolev carrier dictionaries. The final declaration is an ordinary closed
kernel theorem, consuming the actual producer rather than assuming an atlas. -/
open Lean Meta Elab Command in
elab "derive_phase_irreducible_manifold " target:ident : command => do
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
      throwError "Generic irreducible manifold theorem is not closed"
    let name := (← getCurrNamespace) ++ target.getId
    addDecl (.thmDecl {name,levelParams := producer.levelParams,type,value})

derive_phase_irreducible_manifold regular_irreducible_manifold
end IndexTheory.Index.PhaseIrreducibleManifold
#lint- only unusedArguments simpNF synTaut
