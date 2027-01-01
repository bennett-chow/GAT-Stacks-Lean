import IndexTheory.Index.ActualK4FullBoundFromGradient4
import IndexTheory.Index.ReducedCoefficientBound
import IndexTheory.Index.SWUniformCurvatureBound4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualSWFullH1FromGradient4
open Lean Meta Elab Term in
elab "joinActualFullFiber% " ht:term " output " ot:term : term => do
  let h ← elabTerm ht none
  let ho ← elabTerm ot none
  let ot ← whnf ho
  unless ot.getAppArgs.size==12 do throwError "Expected the proved literal simultaneous curvature bound"
  let b := ot.getAppArgs
  let ty ← whnf (← inferType h)
  unless ty.isAppOfArity ``Exists 2 do throwError "Expected the proved actual full H1 bound"
  lambdaTelescope ty.getAppArgs[1]! fun ks tail => do
    unless ks.size==1 && tail.isAppOfArity ``And 2 do throwError "Expected nonnegative bound"
    forallTelescopeReducing tail.getAppArgs[1]! fun ps inequality => do
      unless ps.size==1 && inequality.isAppOfArity ``LE.le 4 do throwError "Expected literal K4 coefficient norm bound"
      let lhs := inequality.getAppArgs[2]!
      let outNorm := inequality.getAppArgs[3]!.getAppArgs.back!
      unless lhs.isAppOfArity ``Norm.norm 3 && outNorm.isAppOfArity ``Norm.norm 3 do
        throwError "Expected original H1 and physical L2 norms"
      let ny := lhs.getAppArgs
      let nw := outNorm.getAppArgs
      let P ← inferType ps[0]!
      let X := b[0]!
      let xt ← whnf X
      unless xt.isAppOfArity ``Prod 2 do throwError "Expected the original coefficient-spinor product"
      unless ← isDefEq xt.getAppArgs[0]! P do throwError "Original K4 carrier mismatch"
      let π := mkAppN (mkConst ``Prod.fst [← getDecLevel P,← getDecLevel xt.getAppArgs[1]!])
        #[P,xt.getAppArgs[1]!]
      let r ← mkLambdaFVars ps ny[2]!
      let d ← mkLambdaFVars ps nw[2]!
      return mkAppN (mkConst ``ReducedCoefficientBound.uniform_on_fiber
        [← getDecLevel X,← getDecLevel P,← getDecLevel b[1]!,← getDecLevel b[2]!,
          ← getDecLevel ny[0]!,← getDecLevel nw[0]!])
        #[X,P,b[1]!,b[2]!,ny[0]!,nw[0]!,b[4]!,ny[1]!,nw[1]!,b[6]!,b[7]!,π,r,d,b[8]!,b[9]!,h,ho]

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

/-- Conditional full original H1 coefficient bound on every literal SW fiber.
The actual noncircular spinor/curvature bound and exact selected K4 d-plus are
composed with the actual H1 coercive bound. The geometric gradient-closure
premise is explicit and does not follow merely from finite kernel dimension. -/
abbrev actual_uniform_original_full_H1_bound_of_gradient_closure
    (hgrad : ∀ v : MetricCotangentH1Real.realH1Subspace Q σ a₀ b₀ ha₀ hb₀,
      ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ v=0 →
      MetricCotangentH1Real.realInclusion Q σ a₀ b₀ ha₀ hb₀ v ∈
        closure (Set.range (fun f : C^∞⟮I,M;ℝ⟯ =>
          MetricCotangentL2Real.realSmoothEmbedding Q
            (Spin4.WeakLocalization4.cutoffDifferential f.contMDiff))))
    (β : MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀)
    (u : HermitianSectionH4.H4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb) :=
  joinActualFullFiber%
    (ActualK4FullBoundFromGradient4.actual_original_K4_full_H1_bound_of_gradient_closure
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ hgrad)
    output (SWUniformCurvatureBound4.positive_uniform_quadratic_curvature_dPlus_bound
      C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ β u)
end IndexTheory.Index.ActualSWFullH1FromGradient4
#print axioms IndexTheory.Index.ActualSWFullH1FromGradient4.actual_uniform_original_full_H1_bound_of_gradient_closure
#lint- only unusedArguments simpNF synTaut
