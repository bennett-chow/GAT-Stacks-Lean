import IndexTheory.Index.CompletedCurvatureFamilies4
import IndexTheory.Index.SWUniformCurvatureBound4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWUniformFamilies4
@[instance_reducible] private def originalZero (F : Type*) [NormedAddCommGroup F] : Zero F := inferInstance
private theorem literal_family_bound
    {X F R Z : Type*} [Zero F] [Norm Z]
    (G : X → F) (f : X → R) (k : R → Z) (P : X → ℝ → Prop)
    (h : ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ η, ‖k η‖≤L → ∀ x,
      G x=0 → f x=η → P x B) :
    ∀ L : ℝ, 0 ≤ L → ∃ B : ℝ, 0 ≤ B ∧ ∀ η, ‖k η‖≤L → ∀ x,
      G x=0 → f x=η → P x B := h

open Lean Meta Elab Term in
elab "literalOriginalFamilyBound% " ht:term " dirac " dt:term " curvature " ft:term : term => do
  let h ← elabTerm ht none
  let hd ← elabTerm dt none
  let hf ← elabTerm ft none
  let dt ← instantiateMVars (← inferType hd)
  let ft ← instantiateMVars (← inferType hf)
  unless dt.isAppOfArity ``ContDiff 10 && ft.isAppOfArity ``ContDiff 10 do
    throwError "Expected the original Dirac and curvature maps"
  let da := dt.getAppArgs
  let fa := ft.getAppArgs
  let (Z,nz,k,P) ← forallTelescopeReducing (← inferType h) fun ls body => do
    unless ls.size==2 && body.isAppOfArity ``Exists 2 do throwError "Expected uniform parameter-ball radius"
    lambdaTelescope body.getAppArgs[1]! fun ks tail => do
      unless ks.size==1 && tail.isAppOfArity ``And 2 do throwError "Expected nonnegative bound"
      forallTelescopeReducing tail.getAppArgs[1]! fun xs conclusion => do
        unless xs.size==5 do throwError "Expected parameter, physical-ball hypothesis, and original fiber equations"
        let gate ← instantiateMVars (← inferType xs[1]!)
        unless gate.isAppOfArity ``LE.le 4 do throwError "Expected physical parameter norm inequality"
        let norm := gate.getAppArgs[2]!
        unless norm.isAppOfArity ``Norm.norm 3 do throwError "Expected original physical parameter L2 norm"
        let na := norm.getAppArgs
        let k ← mkLambdaFVars #[xs[0]!] na[2]!
        let P ← mkLambdaFVars #[xs[2]!,ks[0]!] conclusion
        pure (na[0]!,na[1]!,k,P)
  let F := da[5]!
  let zf := mkAppN (mkConst ``originalZero [← getDecLevel F]) #[F,da[6]!]
  return mkAppN (mkConst ``literal_family_bound
    [← getDecLevel da[2]!,← getDecLevel F,← getDecLevel fa[5]!,← getDecLevel Z])
    #[da[2]!,F,fa[5]!,Z,zf,nz,da[9]!,fa[9]!,k,P,h]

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

/-- One physical-spinor L2 bound simultaneously for all literal original SW fibers whose perturbations lie in a prescribed physical L2 ball. No coefficient bound is assumed. -/
abbrev positive_uniform_spinor_family_bound
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  literalOriginalFamilyBound%
    (CompletedBoundedParameters4.uniform_coulomb_spinor_bound_on_parameter_ball
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    dirac ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    curvature ((SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u).1)
/-- One simultaneous quadratic, positive-curvature and Coulomb-displacement d-plus L2 bound before all literal original SW fibers in a prescribed physical L2 perturbation ball. -/
abbrev positive_uniform_quadratic_curvature_dPlus_family_bound
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  literalOriginalFamilyBound%
    (CompletedCurvatureFamilies4.uniform_coulomb_quadratic_curvature_dPlus_family_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    dirac ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    curvature ((SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u).1)
end IndexTheory.Index.SWUniformFamilies4
#print axioms IndexTheory.Index.SWUniformFamilies4.positive_uniform_spinor_family_bound
#print axioms IndexTheory.Index.SWUniformFamilies4.positive_uniform_quadratic_curvature_dPlus_family_bound
#lint- only unusedArguments simpNF synTaut
