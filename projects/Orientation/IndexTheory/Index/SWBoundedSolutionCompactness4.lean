import IndexTheory.Index.BoundedSolutionCompactness
import IndexTheory.Index.NamedKernelH4Compactness4
import IndexTheory.Index.SWCurvatureSolutionRecovery4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWBoundedSolutionCompactness4
open Filter Topology
@[instance_reducible] private def originalZero (F : Type*) [NormedAddCommGroup F] : Zero F := inferInstance
private theorem exists_actual_limit {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedAddCommGroup E] [Zero F]
    (G : P × E → F) (f1 : P × E → Z) (η : Z)
    (x : ℕ → P × E) (φ : ℕ → ℕ) (y : P × E)
    (h : Tendsto (fun n => x (φ n)) atTop (𝓝 y) ∧ G y=0 ∧ f1 y=η) :
    ∃ z : P × E, G z=0 ∧ f1 z=η ∧
      Tendsto (fun n => x (φ n)) atTop (𝓝 z) :=
  ⟨y,h.2.1,h.2.2,h.1⟩

open Lean Meta Elab Term in
elab "storedBoundedCompactness% " ct:term " on " gt:term " recovery " rt:term
    " kernel " kt:term " spinor " ut:term : term => do
  let hc ← elabTerm ct none
  let hg ← elabTerm gt none
  let hr ← elabTerm rt none
  let hk ← elabTerm kt none
  let u ← elabTerm ut none
  let ty ← whnf (← inferType hc)
  unless ty.isAppOfArity ``And 2 do throwError "Expected actual curvature calculus"
  let c1 := ty.getAppArgs[0]!
  let cg ← instantiateMVars (← inferType hg)
  unless c1.isAppOfArity ``ContDiff 10 && cg.isAppOfArity ``ContDiff 10 do
    throwError "Expected actual original-carrier maps"
  let a1 := c1.getAppArgs
  let ag := cg.getAppArgs
  let prod := ag[2]!.getAppArgs
  let ng := ag[3]!.getAppArgs
  let P := prod[0]!
  let E := prod[1]!
  let F := ag[5]!
  let Z := a1[5]!
  let G := ag[9]!
  let f1 := a1[9]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let uz ← getDecLevel Z
  let zf := mkAppN (mkConst ``originalZero [uf]) #[F,ag[6]!]
  let (A,V,normA,normV,D,toL2) ← forallTelescopeReducing (← inferType hk) fun ks _ => do
    unless ks.size == 9 do throwError "Expected actual named-kernel compactness with nine data arguments"
    let aTy ← whnf (← inferType ks[4]!)
    let A := aTy.bindingBody!
    let na ← forallTelescopeReducing (← inferType ks[5]!) fun _ b => do
      unless b.isAppOfArity ``LE.le 4 do throwError "Expected original coefficient norm bound"
      let norm := b.getAppArgs[2]!
      unless norm.isAppOfArity ``Norm.norm 3 do throwError "Expected literal original coefficient norm"
      pure norm.getAppArgs[1]!
    let (V,nv,i) ← forallTelescopeReducing (← inferType ks[7]!) fun _ b => do
      unless b.isAppOfArity ``LE.le 4 do throwError "Expected original L2 norm bound"
      let norm := b.getAppArgs[2]!
      unless norm.isAppOfArity ``Norm.norm 3 do throwError "Expected literal original L2 norm"
      pure (norm.getAppArgs[0]!,norm.getAppArgs[1]!,norm.getAppArgs[2]!.appFn!)
    let D ← forallTelescopeReducing (← inferType ks[8]!) fun ns eq => do
      unless ns.size == 1 && eq.isAppOfArity ``Eq 3 do
        throwError "Expected genuine named Dirac kernel equation"
      let lhs := eq.getAppArgs[1]!
      let an := mkApp ks[4]! ns[0]!
      let sn := mkApp ks[6]! ns[0]!
      withLocalDeclD `actualCoefficient A fun a =>
        withLocalDeclD `actualSpinor E fun v => do
          let body := lhs.replace fun e => if e == an then some a else if e == sn then some v else none
          mkLambdaFVars #[a,v] body
    pure (A,V,na,nv,D,i)
  let ua ← getDecLevel A
  let uv ← getDecLevel V
  let coefficient ← withLocalDeclD `p P fun p => do
    withLocalDeclD `v E fun v => do
      let pair := mkAppN (mkConst ``Prod.mk [up,ue]) #[P,E,p,v]
      let mut value := (mkApp G pair).headBeta
      while value.isApp && value.getAppFn.isLambda do value := value.headBeta
      let d := value.appFn!.getAppArgs.back!
      let a := d.getAppArgs.back!
      let reducePair := fun e =>
        match e with
        | .proj ``Prod 0 pair =>
          if pair.isAppOfArity ``Prod.mk 4 then some pair.getAppArgs[2]! else none
        | _ =>
          if e.isAppOfArity ``Prod.fst 3 && e.getAppArgs[2]!.isAppOfArity ``Prod.mk 4 then
            some e.getAppArgs[2]!.getAppArgs[2]!
          else none
      mkLambdaFVars #[p] (((a.replace reducePair).replace reducePair).replace reducePair)
  let hG ← mkEqRefl G
  forallTelescopeReducing (← inferType hr) fun xs body => do
    unless xs.size == 3 && body.isAppOfArity ``And 2 do
      throwError "Expected actual T3 left inverse and fixed parameter recovery"
    let recovery := mkAppN (mkConst ``And.right)
      #[body.getAppArgs[0]!,body.getAppArgs[1]!,mkAppN hr xs]
    let hrec ← forallTelescopeReducing (← inferType recovery) fun ys conclusion => do
      let conclusion ← whnf conclusion
      unless ys.size == 5 && conclusion.isAppOfArity ``And 2 do
        throwError "Expected actual same-subsequence solution limit; binders {ys.size}; head {conclusion.getAppFn}"
      let tendsto := conclusion.getAppArgs[0]!
      unless tendsto.isAppOf ``Filter.Tendsto do throwError "Expected actual product convergence"
      let y := tendsto.getAppArgs.back!.getAppArgs.back!
      let result := mkAppN (mkConst ``exists_actual_limit [up,ue,uf,uz])
        #[P,E,F,Z,ng[2]!,ng[3]!,zf,G,f1,xs[2]!,ys[0]!,ys[2]!,y,mkAppN recovery ys]
      mkLambdaFVars ys result
    let args := #[P,E,F,Z,A,V,ng[2]!,ng[3]!,zf,normA,normV,
      D,coefficient,toL2,G,f1,u,xs[2]!,hG,hk,hrec]
    let subseq := mkAppN (mkConst ``BoundedSolutionCompactness.solution_subsequence [up,ue,uf,uz,ua,uv]) args
    let compactProof := mkAppN (mkConst ``BoundedSolutionCompactness.isCompact_solution_set [up,ue,uf,uz,ua,uv]) args
    let result := mkAppN (mkConst ``And.intro)
      #[← inferType subseq,← inferType compactProof,subseq,compactProof]
    mkLambdaFVars xs result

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

/-- Actual fixed-parameter SW solution subsequences and compactness on original
K4/H4 carriers. Genuine named-Dirac H5/Rellich and actual curvature reconstruction
discharge the intermediate premises. Explicit uniform original real-H4 coefficient
and original L2-spinor bounds, and the actual T3 left inverse, remain hypotheses. -/
abbrev positive_solution_compactness_of_hodge_left_inverse_and_bounds
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedBoundedCompactness%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    recovery (SWCurvatureSolutionRecovery4.positive_solution_same_subsequence_of_hodge_left_inverse
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    kernel (NamedKernelH4Compactness4.positive_named_kernel_H4_subsequence
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb)
    spinor u
end IndexTheory.Index.SWBoundedSolutionCompactness4
#lint- only unusedArguments simpNF synTaut
