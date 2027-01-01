import IndexTheory.Index.PhaseKernelFredholm
import IndexTheory.Index.UniversalFirstParameter4
import IndexTheory.Index.UniversalPhaseSplit4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.UniversalPhaseIndex4
open Set Filter Topology Metric
open scoped ContDiff
open CirclePhaseSlice RegularPhaseSlice UniversalPhaseSlice4 UniversalPhaseSplit4
private theorem restricted_fst_eq {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P × E → F) (x : P × E) :
    LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x =
      (ContinuousLinearMap.fst ℝ P E).domRestrict (fderiv ℝ f x).ker := by
  unfold LevelSetFredholmCriticalValues.restrictedDerivative
  rw [show fderiv ℝ (Prod.fst : P × E → P) x = ContinuousLinearMap.fst ℝ P E from
    (ContinuousLinearMap.fst ℝ P E).fderiv]
  rfl

private theorem phase_index_package {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    (f : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hfirst : ∀ x : P × E, u+x.2≠0 → f x=0 →
      (LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x).IsFredholm ∧
      (LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x).toLinearMap.index =
        2*(D x.1).toLinearMap.index ∧
      (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x) →
        Function.Surjective (D x.1)))
    (hphase :
    ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      let ℓ := innerSL ℂ (u+x0.2)
      let J := jointEquation f u (u+x0.2)
      let L := phaseFunctional (A := P) ℓ
      x0 ∈ phaseSliceSet f u ℓ ∧ ContDiff ℝ ∞ J ∧
      ∀ x : P × E, x ∈ phaseSliceSet f u ℓ →
        (fderiv ℝ f x) (0,Complex.I • (u+x.2))=0 ∧
        L (0,Complex.I • (u+x.2))=(ℓ (u+x.2)).re ∧
        ∃ R : F →L[ℝ] P × E,
          (fderiv ℝ f x).comp R=ContinuousLinearMap.id ℝ F ∧
          HasFDerivAt J ((fderiv ℝ f x).prod L) x ∧
          (fderiv ℝ J x).comp (jointRightInverse R L (0,Complex.I • (u+x.2)))=
            ContinuousLinearMap.id ℝ (F × ℝ) ∧
          (∀ y : F × ℝ,
            jointRightInverse R L (0,Complex.I • (u+x.2)) y=
              R y.1+((y.2-L (R y.1))/(ℓ (u+x.2)).re) • (0,Complex.I • (u+x.2))) ∧
          ∃ S : F →L[ℝ] L.ker,
            ((fderiv ℝ f x).comp L.ker.subtypeL).comp S=ContinuousLinearMap.id ℝ F ) :
    ∀ x0 : P × E, x0 ∈ UniversalCircle4.nonzeroKernel f u →
      let ℓ := innerSL ℂ (u+x0.2)
      let J := jointEquation f u (u+x0.2)
      ∀ x : P × E, x ∈ phaseSliceSet f u ℓ →
        (LevelSetFredholmCriticalValues.restrictedDerivative J Prod.fst x).IsFredholm ∧
        (LevelSetFredholmCriticalValues.restrictedDerivative J Prod.fst x).toLinearMap.index =
          2*(D x.1).toLinearMap.index-1 ∧
        (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative J Prod.fst x) ↔
          Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f Prod.fst x)) ∧
        (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative J Prod.fst x) →
          Function.Surjective (D x.1)) := by
  intro x0 hx0
  dsimp only
  let ℓ := innerSL ℂ (u+x0.2)
  let J := jointEquation f u (u+x0.2)
  obtain ⟨_,_,hs⟩ := hphase x0 hx0
  intro x hx
  have hn : u+x.2≠0 := by
    intro hz
    have hp := hx.2.2
    rw [hz,map_zero] at hp
    exact lt_irrefl 0 hp
  have hf := hfirst x hn hx.1
  obtain ⟨ho,hLo,R,_,hJ,_⟩ := hs x hx
  have hp := PhaseKernelFredholm.joint_restriction_fredholm
    (fderiv ℝ f x) (ContinuousLinearMap.fst ℝ P E)
    ((restricted_fst_eq f x) ▸ hf.1)
    (phaseFunctional (A := P) ℓ) (0,Complex.I • (u+x.2)) ho rfl
    (by rw [hLo]; exact ne_of_gt hx.2.2)
  rw [restricted_fst_eq J x,hJ.fderiv]
  refine ⟨hp.1,?_,?_,?_⟩
  · rw [hp.2.1,← restricted_fst_eq f x,hf.2.1]
  · rw [restricted_fst_eq f x]
    exact hp.2.2
  · intro hsurj
    apply hf.2.2
    rw [restricted_fst_eq f x]
    exact hp.2.2.mp hsurj

open Lean Meta Elab Term in
elab "storedPhaseIndex% " ht:term " first " ft:term " phase " st:term " spinor " ut:term " complex " ent:term ", " fnt:term : term => do
  let h ← elabTerm ht none
  let hs ← elabTerm st none
  let hf ← elabTerm ft none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let cd ← instantiateMVars (← inferType h)
  unless cd.isAppOfArity ``ContDiff 10 do throwError "Expected actual shifted Coulomb smoothness"
  let ca := cd.getAppArgs
  let prod := ca[2]!.getAppArgs
  let ng := ca[3]!.getAppArgs
  let ns := ca[4]!.getAppArgs
  unless prod.size == 2 && ng.size == 4 do throwError "Expected original K4-first product"
  let P := prod[0]!
  let E := prod[1]!
  let F := ca[5]!
  let f := ca[9]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  withLocalDeclD `p P fun p => do
    withLocalDeclD `v E fun v => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[P,E,p,v]
      let mut value := (mkApp f pair).headBeta
      while value.isApp && value.getAppFn.isLambda do
        value := value.headBeta
      let da := value.appFn!.getAppArgs
      unless da.size > 0 do throwError "Expected actual complex-linear application, expression: {value}"
      let d := da.back!
      let dty ← inferType d
      unless dty.isAppOfArity ``ContinuousLinearMap 13 do
        throwError "Expected original named complex CLM, found {dty}"
      let reducePair := fun e =>
        match e with
        | .proj ``Prod 0 pair =>
          if pair.isAppOfArity ``Prod.mk 4 then some pair.getAppArgs[2]! else none
        | _ =>
          if e.isAppOfArity ``Prod.fst 3 && e.getAppArgs[2]!.isAppOfArity ``Prod.mk 4 then
            some e.getAppArgs[2]!.getAppArgs[2]!
          else none
      let d := ((d.replace reducePair).replace reducePair).replace reducePair
      let D ← mkLambdaFVars #[p] d
      return mkAppN (mkConst ``phase_index_package [up,ue,uf])
        #[P,E,F,ng[2]!,ns[6]!,ng[3]!,en,ns[7]!,ca[6]!,fn,ca[7]!,f,D,u,hf,hs]
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH4Real MetricCotangentImaginaryH4 Spin4
open scoped Manifold ContDiff Topology
/-- On every actual positive phase slice, the first derivative has index
2 times the SAME genuine complex Dirac index minus one. Its regularity is
equivalent to regularity before the phase constraint. -/
abbrev positive_phase_first_projection_index
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
  {κ : Type*} {C : SpinCCocycle4 I M κ}
  (q : κ → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {K : Type*} [Fintype K]
  (η : SmoothPartitionOfUnity K I M Set.univ) (c d : K → M)
  (hc : ∀ k, tsupport (η k) ⊆ (chartAt H (c k)).source)
  (hd : ∀ k, tsupport (η k) ⊆ C.baseSet (C.indexAt (d k)))

    (β : realH4Subspace Q ρ a b ha hb)
    (u : HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd)
    [ConnectedSpace M] :=
  storedPhaseIndex%
    ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q ρ a b ha hb q hm hq η c d hc hd β u).1)
    first (UniversalFirstParameter4.positive_first_projection_at_all_points
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    phase (UniversalPhaseSplit4.positive_joint_phase_split
      Q ρ a b ha hb q hm hq η c d hc hd β u)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g η c d hc hd),
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g η c d hc hd).toNormedSpace
end IndexTheory.Index.UniversalPhaseIndex4
#lint- only unusedArguments simpNF synTaut
