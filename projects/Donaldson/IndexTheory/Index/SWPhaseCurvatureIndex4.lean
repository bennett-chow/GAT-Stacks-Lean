import IndexTheory.Index.PhaseInvariantObservable
import IndexTheory.Index.SWCurvatureFredholm4
import IndexTheory.Index.SWParameterQuotient4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWPhaseCurvatureIndex4
open Set Filter Topology Metric
open scoped ContDiff
open CirclePhaseSlice RegularPhaseSlice UniversalPhaseSlice4 UniversalPhaseSplit4
private theorem originalTower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] : IsScalarTower ℝ ℂ E := inferInstance
private theorem phase_one {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : P × E → F) (g : P × E → Z) (D : P → E →L[ℂ] F) (u : E)
    (hindex : ∀ x : P × E, u+x.2≠0 → f x=0 →
      (LevelSetFredholmCriticalValues.restrictedDerivative f g x).IsFredholm ∧
      (LevelSetFredholmCriticalValues.restrictedDerivative f g x).toLinearMap.index =
        2*(D x.1).toLinearMap.index)
    (hg : ContDiff ℝ ∞ g)
    (hinv : ∀ (z : Circle) x, g (UniversalCircle4.shiftCircle u z x)=g x)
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
        (LevelSetFredholmCriticalValues.restrictedDerivative J g x).IsFredholm ∧
        (LevelSetFredholmCriticalValues.restrictedDerivative J g x).toLinearMap.index =
          2*(D x.1).toLinearMap.index-1 ∧
        (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative J g x) ↔
          Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative f g x)) := by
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
  have hf := hindex x hn hx.1
  obtain ⟨ho,hLo,R,_,hJ,_⟩ := hs x hx
  have h := PhaseInvariantObservable.phase_restricted_observable f J g u x
    (phaseFunctional (A := P) ℓ) hg hinv hJ ho
    (by rw [hLo];exact ne_of_gt hx.2.2) hf.1
  exact ⟨h.1,h.2.1.trans (congrArg (fun k : ℤ => k-1) hf.2),h.2.2⟩

open Lean Meta Elab Term in
elab "storedPhaseCurvature% " ct:term " on " gt:term " indices " it:term
    " phase " pt:term " invariant " vt:term " spinor " ut:term
    " complex " ent:term "," fnt:term : term => do
  let hc ← elabTerm ct none
  let hg ← elabTerm gt none
  let hi ← elabTerm it none
  let hp ← elabTerm pt none
  let hv ← elabTerm vt none
  let u ← elabTerm ut none
  let en ← elabTerm ent none
  let fn ← elabTerm fnt none
  let ty ← whnf (← inferType hc)
  unless ty.isAppOfArity ``And 2 do throwError "Expected actual two curvature maps"
  let c1 := ty.getAppArgs[0]!
  let tail := ty.getAppArgs[1]!
  let c2 := tail.getAppArgs[0]!
  let smooth1 := mkAppN (mkConst ``And.left) #[c1,tail,hc]
  let tp := mkAppN (mkConst ``And.right) #[c1,tail,hc]
  let smooth2 := mkAppN (mkConst ``And.left) #[c2,tail.getAppArgs[1]!,tp]
  let cg ← instantiateMVars (← inferType hg)
  unless c1.isAppOfArity ``ContDiff 10 && c2.isAppOfArity ``ContDiff 10 &&
      cg.isAppOfArity ``ContDiff 10 do throwError "Expected actual smooth equations"
  let a1 := c1.getAppArgs
  let a2 := c2.getAppArgs
  let ag := cg.getAppArgs
  let prod := ag[2]!.getAppArgs
  let ng := ag[3]!.getAppArgs
  let ns := ag[4]!.getAppArgs
  let iv ← whnf (← inferType hv)
  unless iv.isAppOfArity ``And 2 && iv.getAppArgs[1]!.isAppOfArity ``And 2 do
    throwError "Expected two actual physical Circle invariance laws"
  let inv1 := mkAppN (mkConst ``And.left) #[iv.getAppArgs[0]!,iv.getAppArgs[1]!,hv]
  let ivp := mkAppN (mkConst ``And.right) #[iv.getAppArgs[0]!,iv.getAppArgs[1]!,hv]
  let ivt := iv.getAppArgs[1]!
  let inv2 := mkAppN (mkConst ``And.left) #[ivt.getAppArgs[0]!,ivt.getAppArgs[1]!,ivp]
  let P := prod[0]!
  let E := prod[1]!
  let F := ag[5]!
  let Z := a1[5]!
  let G := ag[9]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let uz ← getDecLevel Z
  let tower := mkAppN (mkConst ``originalTower [ue]) #[E,ng[3]!,en]
  withLocalDeclD `p P fun p => do
    withLocalDeclD `v E fun v => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[P,E,p,v]
      let mut value := (mkApp G pair).headBeta
      while value.isApp && value.getAppFn.isLambda do value := value.headBeta
      let d := value.appFn!.getAppArgs.back!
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
      forallTelescopeReducing (← inferType hi) fun xs conclusion => do
        unless xs.size == 6 do throwError "Expected actual T3, inverse laws and nonzero-level point"
        let mut proof := mkAppN hi xs
        let mut t := conclusion
        let mut proofs := #[]
        let mut types := #[]
        for _ in [:4] do
          unless t.isAppOfArity ``And 2 do throwError "Expected two actual Fredholm and index statements"
          proofs := proofs.push (mkAppN (mkConst ``And.left) #[t.getAppArgs[0]!,t.getAppArgs[1]!,proof])
          types := types.push t.getAppArgs[0]!
          proof := mkAppN (mkConst ``And.right) #[t.getAppArgs[0]!,t.getAppArgs[1]!,proof]
          t ← whnf t.getAppArgs[1]!
        let index1 ← mkLambdaFVars xs[3:] (mkAppN (mkConst ``And.intro)
          #[types[0]!,types[2]!,proofs[0]!,proofs[2]!])
        let index2 ← mkLambdaFVars xs[3:] (mkAppN (mkConst ``And.intro)
          #[types[1]!,types[3]!,proofs[1]!,proofs[3]!])
        let argsBase := #[P,E,F,Z,ng[2]!,ns[6]!,ng[3]!,en,ns[7]!,tower,
          ag[6]!,fn,ag[7]!,a1[6]!,a1[7]!,G]
        let one1 := mkAppN (mkConst ``phase_one [up,ue,uf,uz])
          (argsBase ++ #[a1[9]!,D,u,index1,smooth1,inv1,hp])
        let one2 := mkAppN (mkConst ``phase_one [up,ue,uf,uz])
          (argsBase ++ #[a2[9]!,D,u,index2,smooth2,inv2,hp])
        let both := mkAppN (mkConst ``And.intro) #[← inferType one1,← inferType one2,one1,one2]
        mkLambdaFVars xs[:3] both

open Bundle Set DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4 Spin4.DeterminantCurvatureDescent4
open DeterminantCurvatureVariation4 SmoothDPlus4
open MetricComplexTwoForm4 MetricSelfDualSmoothProjection4
open MetricTwoFormRange4 HermitianSectionH3ClosedRange
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))

variable {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- Both SAME actual curvature maps have phase-restricted real Fredholm index
2k−1. The full surjectivity condition is unchanged by the actual transverse phase
constraint. The actual T3 inverse premise remains explicit; no quotient atlas
or compactness is assumed. -/
abbrev positive_phase_curvature_indices_of_hodge_inverse
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) [ConnectedSpace M] :=
  storedPhaseCurvature%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    indices (SWCurvatureFredholm4.positive_parameter_indices_of_hodge_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    phase (UniversalPhaseSplit4.positive_joint_phase_split
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u)
    invariant (SWParameterQuotient4.positive_parameter_quotient
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    spinor u
    complex (HermitianSectionH4.h4InnerProductSpace
      (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      (HermitianSectionH3.h3InnerProductSpace
        (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb).toNormedSpace
end IndexTheory.Index.SWPhaseCurvatureIndex4
#lint- only unusedArguments simpNF synTaut
