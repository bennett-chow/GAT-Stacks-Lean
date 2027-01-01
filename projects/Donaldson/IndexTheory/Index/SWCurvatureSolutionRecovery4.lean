import IndexTheory.Index.CurvatureSolutionRecovery
import IndexTheory.Index.SWCurvatureCalculus4
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SWCurvatureSolutionRecovery4
open scoped ContDiff
private abbrev recovery_package {P E F Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (f1 : P × E → Z) (G : P × E → F)
    (h1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G) :=
  fun (T3 : Z →L[ℝ] P) (hl : T3.comp L=ContinuousLinearMap.id ℝ P) (η : Z) =>
    And.intro (CurvatureSolutionRecovery.reconstruction L T3 hl B c η u f1 h1)
      (CurvatureSolutionRecovery.same_subsequence_solution_limit
        L T3 hl B c η u f1 G h1 hg.continuous)

open Lean Meta Elab Term in
elab "storedActualRecovery% " ct:term " on " gt:term " spinor " ut:term : term => do
  let hc ← elabTerm ct none
  let hg ← elabTerm gt none
  let u ← elabTerm ut none
  let ty ← whnf (← inferType hc)
  unless ty.isAppOfArity ``And 2 do throwError "Expected actual curvature calculus"
  let c1 := ty.getAppArgs[0]!
  let c2 := ty.getAppArgs[1]!.getAppArgs[0]!
  let cg ← instantiateMVars (← inferType hg)
  unless c1.isAppOfArity ``ContDiff 10 && c2.isAppOfArity ``ContDiff 10 &&
      cg.isAppOfArity ``ContDiff 10 do throwError "Expected actual original-carrier maps"
  let a1 := c1.getAppArgs
  let a2 := c2.getAppArgs
  let ag := cg.getAppArgs
  let prod := ag[2]!.getAppArgs
  let ng := ag[3]!.getAppArgs
  let ns := ag[4]!.getAppArgs
  let f1 := a1[9]!
  let as1 := f1.getAppArgs
  let as2 := a2[9]!.getAppArgs
  unless as1.size > 3 && as2.size > 1 do throwError "Expected actual quadratic and affine formulas"
  let L := as2[as2.size-2]!
  let c := as2.back!
  let B := as1[as1.size-3]!
  let G := ag[9]!
  let P := prod[0]!
  let E := prod[1]!
  let F := ag[5]!
  let Z := a1[5]!
  let up ← getDecLevel P
  let ue ← getDecLevel E
  let uf ← getDecLevel F
  let uz ← getDecLevel Z
  let h1 ← mkEqRefl f1
  return mkAppN (mkConst ``recovery_package [up,ue,uf,uz])
    #[P,E,F,Z,ng[2]!,ns[6]!,ng[3]!,ns[7]!,ag[6]!,ag[7]!,a1[6]!,a1[7]!,
      L,B,c,u,f1,G,h1,hg]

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

/-- The actual signed SW curvature equation proves the Coulomb reconstruction
identity. On any supplied converging physical-spinor subsequence, the SAME
original K4/H4 solution pairs converge and their actual limit solves both equations.
T3 needs only its actual left inverse identity; no reconstruction premise remains. -/
abbrev positive_solution_same_subsequence_of_hodge_left_inverse
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  storedActualRecovery%
    (SWCurvatureCalculus4.positive_parameter_calculus
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
    on ((CoulombJointCalculus4.positive_coulomb_joint_calculus
      Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb β u).1)
    spinor u
end IndexTheory.Index.SWCurvatureSolutionRecovery4
#lint- only unusedArguments simpNF synTaut
