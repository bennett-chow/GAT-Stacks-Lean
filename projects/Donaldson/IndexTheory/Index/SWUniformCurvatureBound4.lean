import IndexTheory.Index.CompletedCurvatureBound4
import IndexTheory.Index.SWUniformQuadraticBound4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWUniformCurvatureBound4
@[instance_reducible] private def originalZero (F : Type*) [NormedAddCommGroup F] : Zero F := inferInstance
private theorem literal_simultaneous_bound
    {X F R V : Type*} [Zero F] [Norm V]
    (G : X → F) (f : X → R) (q c l : X → V)
    (h : ∀ η, ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      G x=0 → f x=η → ‖q x‖≤K ∧ ‖c x‖≤K ∧ ‖l x‖≤K) :
    ∀ η, ∃ K : ℝ, 0 ≤ K ∧ ∀ x,
      G x=0 → f x=η → ‖q x‖≤K ∧ ‖c x‖≤K ∧ ‖l x‖≤K := h

open Lean Meta Elab Term in
elab "literalOriginalCurvatureBound% " ht:term " dirac " dt:term " curvature " ft:term : term => do
  let h ← elabTerm ht none
  let hd ← elabTerm dt none
  let hf ← elabTerm ft none
  let dt ← instantiateMVars (← inferType hd)
  let ft ← instantiateMVars (← inferType hf)
  unless dt.isAppOfArity ``ContDiff 10 && ft.isAppOfArity ``ContDiff 10 do
    throwError "Expected the original Dirac and curvature maps"
  let da := dt.getAppArgs
  let fa := ft.getAppArgs
  let (V,nv,q,c,l) ← forallTelescopeReducing (← inferType h) fun eta body => do
    unless eta.size==1 && body.isAppOfArity ``Exists 2 do throwError "Expected uniform actual parameter bound"
    lambdaTelescope body.getAppArgs[1]! fun ks tail => do
      unless ks.size==1 && tail.isAppOfArity ``And 2 do throwError "Expected nonnegative bound"
      forallTelescopeReducing tail.getAppArgs[1]! fun xs conclusion => do
        unless xs.size==3 && conclusion.isAppOfArity ``And 2 do throwError "Expected simultaneous original fiber bounds"
        let tail := conclusion.getAppArgs[1]!
        unless tail.isAppOfArity ``And 2 do throwError "Expected curvature and d-plus bounds"
        let norms := #[conclusion.getAppArgs[0]!,tail.getAppArgs[0]!,tail.getAppArgs[1]!]
        let mut maps := #[]
        let mut V := mkSort Level.zero
        let mut nv := mkSort Level.zero
        for k in [0:3] do
          let est := norms[k]!
          unless est.isAppOfArity ``LE.le 4 do throwError "Expected physical norm inequality"
          let norm := est.getAppArgs[2]!
          unless norm.isAppOfArity ``Norm.norm 3 do throwError "Expected original physical L2 norm"
          let na := norm.getAppArgs
          V := na[0]!
          nv := na[1]!
          maps := maps.push (← mkLambdaFVars #[xs[0]!] na[2]!)
        pure (V,nv,maps[0]!,maps[1]!,maps[2]!)
  let F := da[5]!
  let zf := mkAppN (mkConst ``originalZero [← getDecLevel F]) #[F,da[6]!]
  return mkAppN (mkConst ``literal_simultaneous_bound
    [← getDecLevel da[2]!,← getDecLevel F,← getDecLevel fa[5]!,← getDecLevel V])
    #[da[2]!,F,fa[5]!,V,zf,nv,da[9]!,fa[9]!,q,c,l,h]

open Bundle Set DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4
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
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)

/-- Uniform physical L2 bounds for the original quadratic spinor term,
perturbed positive curvature, and completed d-plus of the Coulomb displacement,
on the literal original SW fiber. No coefficient bound or T3 is assumed. -/
abbrev positive_uniform_quadratic_curvature_dPlus_bound
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  literalOriginalCurvatureBound%
    (CompletedCurvatureBound4.uniform_coulomb_quadratic_curvature_dPlus_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    dirac ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    curvature ((SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u).1)
end IndexTheory.Index.SWUniformCurvatureBound4
#print axioms IndexTheory.Index.SWUniformCurvatureBound4.positive_uniform_quadratic_curvature_dPlus_bound
#lint- only unusedArguments simpNF synTaut
