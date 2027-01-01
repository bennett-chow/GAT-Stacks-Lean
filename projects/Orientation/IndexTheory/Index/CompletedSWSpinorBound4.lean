import IndexTheory.Index.CompletedSWResidualEstimate4
import IndexTheory.Index.ResidualBoundAffineRestriction
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedSWSpinorBound4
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
private abbrev coefficientNG := jointOriginalNorm% coefficient from
  (InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1
attribute [local instance] coefficientNG

private abbrev spinorNG := jointOriginalNorm% spinor from
  (InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1
attribute [local instance] spinorNG

private abbrev outputNG := jointOriginalNorm% output from
  (InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1
attribute [local instance] outputNG

private theorem complexLinear_map_zero {X Y : Type*}
    [AddCommMonoid X] [TopologicalSpace X]
    [AddCommMonoid Y] [TopologicalSpace Y] [Module ℂ X] [Module ℂ Y]
    (j : X →L[ℂ] Y) : j 0 = 0 := map_zero j
open Lean Meta Elab Term in
elab "originalInclusionZero% " jt:term : term => do
  let j ← elabTerm jt none
  let ty ← instantiateMVars (← inferType j)
  unless ty.isAppOfArity ``ContinuousLinearMap 13 do throwError "Expected original complex-linear inclusion"
  let a := ty.getAppArgs
  return mkAppN (mkConst ``complexLinear_map_zero [← getDecLevel a[5]!,← getDecLevel a[8]!])
    #[a[5]!,a[8]!,a[7]!,a[6]!,a[10]!,a[9]!,a[11]!,a[12]!,j]

@[instance_reducible] private def originalZeroOfNormed (X : Type*) [NormedAddCommGroup X] : Zero X := inferInstance
@[instance_reducible] private def originalAddOfNormed (X : Type*) [NormedAddCommGroup X] : Add X := inferInstance
@[instance_reducible] private def originalNormOfNormed (X : Type*) [NormedAddCommGroup X] : Norm X := inferInstance

open Lean Meta Elab Term in
elab "originalUniformFiber% " ht:term " dirac " dt:term " curvature " ft:term
    " negative " nt:term " exterior " zt:term " zero " ezt:term : term => do
  let h ← elabTerm ht none
  let hd ← elabTerm dt none
  let hf ← elabTerm ft none
  let hn ← elabTerm nt none
  let hz ← elabTerm zt none
  let ez ← elabTerm ezt none
  let hb ← whnf h
  unless hb.isAppOfArity ``ResidualBoundCompletion.from_smooth_agreements 34 do
    throwError "Expected the proved original completed residual estimate"
  let a := hb.getAppArgs
  let td ← instantiateMVars (← inferType hd)
  let tf ← instantiateMVars (← inferType hf)
  let tn ← instantiateMVars (← inferType hn)
  let tz ← instantiateMVars (← inferType hz)
  unless td.isAppOfArity ``ContDiff 10 && tf.isAppOfArity ``Continuous 5 &&
      tn.isAppOfArity ``Continuous 5 && tz.isAppOfArity ``Continuous 5 do
    throwError "Expected original operator calculus and physical inclusions"
  let dv := td.getAppArgs
  let f := tf.getAppArgs
  let n := tn.getAppArgs
  let z := tz.getAppArgs
  let R := f[1]!
  let rs ← whnf R
  unless rs.isAppOfArity ``Subtype 2 do throwError "Expected the actual closed curvature range"
  let ra := rs.getAppArgs
  let jF ← withLocalDeclD `r R fun r => do
    let val := mkAppN (mkConst ``Subtype.val [← getLevel ra[0]!]) #[ra[0]!,ra[1]!,r]
    mkLambdaFVars #[r] (mkApp z[4]! val)
  let zD := mkAppN (mkConst ``originalZeroOfNormed [← getDecLevel dv[5]!]) #[dv[5]!,dv[6]!]
  return mkAppN (mkConst ``ResidualBoundCompletion.uniform_on_fiber
    [← getDecLevel a[0]!,← getDecLevel a[1]!,← getDecLevel dv[5]!,← getDecLevel R,
      ← getDecLevel a[4]!,← getDecLevel a[5]!,← getDecLevel a[6]!])
    #[a[0]!,a[1]!,dv[5]!,R,a[4]!,a[5]!,a[6]!,zD,a[11]!,a[12]!,a[13]!,
      a[18]!,dv[9]!,f[4]!,n[4]!,jF,ez,a[32]!,h]

open Lean Meta Elab Term in
elab "originalAffineFiber% " ht:term " dirac " dt:term " affine " aft:term
    " inclusion " jt:term " base " bt:term " spinor " ut:term : term => do
  let h ← elabTerm ht none
  let hd ← elabTerm dt none
  let haff ← elabTerm aft none
  let j ← elabTerm jt none
  let b ← elabTerm bt none
  let u ← elabTerm ut none
  let hb ← whnf h
  unless hb.isAppOfArity ``ResidualBoundCompletion.uniform_on_fiber 19 do
    throwError "Expected the proved full original fixed-parameter fiber bound"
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
  return mkAppN (mkConst ``ResidualBoundAffineRestriction.restrict_to_affine_slice
    [← getDecLevel a[0]!,← getDecLevel a[1]!,← getDecLevel P,
      ← getDecLevel a[2]!,← getDecLevel a[3]!,← getDecLevel a[4]!])
    #[a[0]!,a[1]!,P,a[2]!,a[3]!,a[4]!,addA,addE,a[7]!,normV,
      a[12]!,a[13]!,fa,a[11]!,j,h,haff,b,u]

/-- The proved H4 residual estimate and the compact scalar lower bound give
uniform physical-spinor control on every actual fixed-curvature Dirac fiber. -/
abbrev uniform_spinor_bound_on_fixed_parameter :=
  let hscalar := SmoothSWSpinorCoercivity4.exists_scalar_lower_bound g
  originalUniformFiber%
    (completed_residual_bound C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀
      hscalar.choose hscalar.choose_spec.2)
    dirac ((InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1)
    curvature (continuous_curvatureResidualH3 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    negative ((HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb).continuous)
    exterior ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb).continuous)
    zero (originalInclusionZero% (HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a b ha hb))

/-- Restriction to the literal original Coulomb affine coefficient slice and
physical shifted spinor, retaining the original signed curvature residual. -/
abbrev uniform_spinor_bound_on_coulomb_fiber (β : A4) (u : P4) :=
  originalAffineFiber%
    (uniform_spinor_bound_on_fixed_parameter C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    dirac ((InferredJointAffine4.positive_joint_calculus Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1)
    affine (curvatureResidualH3_add C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    inclusion (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm κ.1)
    base β spinor u
end IndexTheory.Index.CompletedSWSpinorBound4
#lint- only unusedArguments simpNF synTaut
