import IndexTheory.Index.CompletedSWSpinorBound4
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWUniformSpinorBound4
@[instance_reducible] private def originalZero (F : Type*) [NormedAddCommGroup F] : Zero F := inferInstance
private theorem literal_uniform_bound
    {P E F R V : Type*} [NormedAddCommGroup E] [Zero F] [Norm V]
    (G : P × E → F) (f : P × E → R) (i : E → V) (u : E)
    (h : ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : P × E,
      G x=0 → f x=η → ‖i (u+x.2)‖ ≤ B) :
    ∀ η, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : P × E,
      G x=0 → f x=η → ‖i (u+x.2)‖ ≤ B := h

/- This adapter verifies that the proved affine restriction is definitionally
exactly the already exported original Dirac and curvature parameter maps.
It assembles an ordinary application whose arguments are checked by the kernel. -/
open Lean Meta Elab Term in
elab "storedLiteralSpinorBound% " bt:term " dirac " dt:term
    " curvature " ft:term " spinor " ut:term : term => do
  let bound ← elabTerm bt none
  let hd ← elabTerm dt none
  let hf ← elabTerm ft none
  let u ← elabTerm ut none
  let dt ← instantiateMVars (← inferType hd)
  let ft ← instantiateMVars (← inferType hf)
  unless dt.isAppOfArity ``ContDiff 10 && ft.isAppOfArity ``ContDiff 10 do
    throwError "Expected exact original Dirac and curvature ContDiff producers"
  let da := dt.getAppArgs
  let fa := ft.getAppArgs
  let prod := da[2]!.getAppArgs
  let ng := da[3]!.getAppArgs
  let P := prod[0]!
  let E := prod[1]!
  let F := da[5]!
  let R := fa[5]!
  let (V,nv,i) ← forallTelescopeReducing (← inferType bound) fun eta body => do
    unless eta.size == 1 && body.isAppOfArity ``Exists 2 do
      throwError "Expected actual curvature-parameter uniform bound"
    lambdaTelescope body.getAppArgs[1]! fun ks tail => do
      unless ks.size == 1 && tail.isAppOfArity ``And 2 do
        throwError "Expected nonnegative constant and full-fiber bound"
      forallTelescopeReducing tail.getAppArgs[1]! fun xs conclusion => do
        unless xs.size == 3 && conclusion.isAppOfArity ``LE.le 4 do
          throwError "Expected original point, genuine Dirac zero, and fixed parameter"
        let lhs := conclusion.getAppArgs[2]!
        unless lhs.isAppOfArity ``Norm.norm 3 do
          throwError "Expected original physical-spinor L2 norm"
        let na := lhs.getAppArgs
        pure (na[0]!,na[1]!,na[2]!.appFn!)
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let ur ← getDecLevel R
  let uv ← getDecLevel V
  let zf := mkAppN (mkConst ``originalZero [uf]) #[F,da[6]!]
  return mkAppN (mkConst ``literal_uniform_bound [up,ue,uf,ur,uv])
    #[P,E,F,R,V,ng[3]!,zf,nv,da[9]!,fa[9]!,i,u,bound]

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

/-- Unconditional uniform physical-spinor L2 upper bound on the actual original
Coulomb SW fiber. Both equations are literally the maps already exported by the
existing Dirac and curvature calculi; no upper-bound or T3 premise remains. -/
abbrev positive_uniform_physical_spinor_bound
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedLiteralSpinorBound%
    (CompletedSWSpinorBound4.uniform_spinor_bound_on_coulomb_fiber
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    dirac ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    curvature ((SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u).1)
    spinor u
end IndexTheory.Index.SWUniformSpinorBound4
#print axioms IndexTheory.Index.SWUniformSpinorBound4.positive_uniform_physical_spinor_bound
#lint- only unusedArguments simpNF synTaut
