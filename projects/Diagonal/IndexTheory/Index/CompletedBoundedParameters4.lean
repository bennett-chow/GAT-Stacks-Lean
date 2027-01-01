import IndexTheory.Index.CompletedQuadraticBound4
import IndexTheory.Index.ResidualBoundedParameters
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedBoundedParameters4
open CompletedSWSpinorBound4
@[instance_reducible] private def originalAddOfNormed (X : Type*) [NormedAddCommGroup X] : Add X := inferInstance
@[instance_reducible] private def originalNormOfNormed (X : Type*) [NormedAddCommGroup X] : Norm X := inferInstance
open Lean Meta Elab Term in
elab "boundedOriginalParameters% " ht:term : term => do
  let h ← elabTerm ht none
  let raw ← whnf h
  unless raw.isAppOfArity ``ResidualBoundCompletion.uniform_on_fiber 19 do
    throwError "Expected the actual residual-derived fixed-parameter bound"
  return mkAppN (mkConst ``ResidualBoundedParameters.uniform_on_parameter_ball raw.getAppFn.constLevels!) raw.getAppArgs
open Lean Meta Elab Term in
elab "familyAffineFiber% " ht:term " dirac " dt:term " affine " aft:term
    " inclusion " jt:term " base " bt:term " spinor " ut:term : term => do
  let h ← elabTerm ht none
  let hd ← elabTerm dt none
  let haff ← elabTerm aft none
  let j ← elabTerm jt none
  let b ← elabTerm bt none
  let u ← elabTerm ut none
  let hb ← whnf h
  unless hb.isAppOfArity ``ResidualBoundedParameters.uniform_on_parameter_ball 19 do
    throwError "Expected the proved full original parameter-ball family bound"
  let a := hb.getAppArgs
  let td ← instantiateMVars (← inferType hd)
  unless td.isAppOfArity ``ContDiff 10 do throwError "Expected original joint Dirac calculus"
  let ng := td.getAppArgs[3]!.getAppArgs
  let jt ← instantiateMVars (← inferType j)
  unless jt.isForall do throwError "Expected original Coulomb inclusion"
  let P := jt.bindingDomain!
  let fa ← forallBoundedTelescope (← inferType haff) (some 3) fun xs rhs => do
    unless xs.size==3 && rhs.isAppOfArity ``Eq 3 do
      throwError "Expected actual signed affine curvature identity"
    mkLambdaFVars xs rhs.getAppArgs[2]!
  let addA := mkAppN (mkConst ``originalAddOfNormed [← getDecLevel a[0]!]) #[a[0]!,ng[2]!]
  let addE := mkAppN (mkConst ``originalAddOfNormed [← getDecLevel a[1]!]) #[a[1]!,ng[3]!]
  let normV := mkAppN (mkConst ``originalNormOfNormed [← getDecLevel a[4]!]) #[a[4]!,a[8]!]
  let normZ := mkAppN (mkConst ``originalNormOfNormed [← getDecLevel a[6]!]) #[a[6]!,a[10]!]
  return mkAppN (mkConst ``ResidualBoundedParameters.affine_norm_on_parameter_ball
    [← getDecLevel a[0]!,← getDecLevel a[1]!,← getDecLevel P,
      ← getDecLevel a[2]!,← getDecLevel a[3]!,← getDecLevel a[4]!,← getDecLevel a[6]!])
    #[a[0]!,a[1]!,P,a[2]!,a[3]!,a[4]!,a[6]!,addA,addE,a[7]!,normV,normZ,
      a[12]!,a[13]!,fa,a[11]!,j,a[15]!,h,haff,b,u]

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4 Spin4.QuadraticCompletedRange4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open SmoothSWSpinorCoercivity4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))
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
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩

local notation "A4" => MetricCotangentH4Real.realH4Subspace Q σ a₀ b₀ ha₀ hb₀
local notation "P4" => HermitianSectionH4.H4 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g ρ a b ha hb
local notation "N3" => HermitianSectionH3.H3 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g ρ a b ha hb
local notation "Z3" => HermitianSectionH3.H3 (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
/-- One genuine physical-spinor L2 bound before every perturbation in the given physical L2 ball. -/
abbrev uniform_spinor_bound_on_parameter_ball :=
  boundedOriginalParameters% (CompletedSWSpinorBound4.uniform_spinor_bound_on_fixed_parameter
    C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
/-- One genuine quadratic L2 bound before every perturbation in the given physical L2 ball. -/
abbrev uniform_quadratic_bound_on_parameter_ball :=
  boundedOriginalParameters% (CompletedQuadraticBound4.uniform_quadratic_bound_on_fixed_parameter
    C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
/-- The physical-spinor bound is uniform on the literal original Coulomb family. -/
abbrev uniform_coulomb_spinor_bound_on_parameter_ball (β : A4) (u : P4) :=
  familyAffineFiber%
    (uniform_spinor_bound_on_parameter_ball C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    dirac ((InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1)
    affine (curvatureResidualH3_add C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    inclusion (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm κ.1)
    base β spinor u
end IndexTheory.Index.CompletedBoundedParameters4
#lint- only unusedArguments simpNF synTaut
