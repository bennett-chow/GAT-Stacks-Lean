import IndexTheory.Index.OriginalK4CoordinateMaps4
import IndexTheory.Index.CoulombH1KernelReduction4
import IndexTheory.Index.ReducedCoefficientBound
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalK4ReducedBound4
private theorem norm_eq_of_parts {P Z W : Type*}
    [NormedAddCommGroup Z] [NormedAddCommGroup W]
    (D : P → Z × W) (out : P → W)
    (hz : ∀ p, (D p).1 = 0) (hd : ∀ p, (D p).2 = out p) :
    ∀ p, ‖D p‖ = ‖out p‖ := by
  intro p
  change max ‖(D p).1‖ ‖(D p).2‖ = ‖out p‖
  rw [hz,hd,norm_zero,max_eq_right (norm_nonneg _)]

open Lean Meta Elab Term in
elab "originalK4RightSide% " ht:term : term => do
  let h ← elabTerm ht none
  forallTelescopeReducing (← inferType h) fun xs body => do
    unless xs.size==1 && body.isAppOfArity ``Eq 3 do
      throwError "Expected the proved original K4 pointwise d-plus agreement"
    return ← mkLambdaFVars xs body.getAppArgs[2]!

open Lean Meta Elab Term in
elab "originalK4OutputNorm% " ct:term " map " dt:term
    " zero " zt:term " agreement " ht:term : term => do
  let c ← elabTerm ct none
  let d ← elabTerm dt none
  let hz ← elabTerm zt none
  let h ← elabTerm ht none
  let rc ← whnf c
  unless rc.isAppOfArity ``CoulombMaxPeetre.consequences 17 do
    throwError "Expected the proved original Coulomb consequences"
  let a := rc.getAppArgs
  forallTelescopeReducing (← inferType h) fun xs body => do
    unless xs.size==1 && body.isAppOfArity ``Eq 3 do
      throwError "Expected the actual original pointwise d-plus agreement"
    let P ← inferType xs[0]!
    let out ← mkLambdaFVars xs body.getAppArgs[2]!
    return mkAppN (mkConst ``norm_eq_of_parts
      [← getDecLevel P,← getDecLevel a[1]!,← getDecLevel a[2]!])
      #[P,a[1]!,a[2]!,a[7]!,a[9]!,d,out,hz,h]

open Lean Meta Elab Term in
elab "originalK4RestrictBound% " jt:term " reduction " rt:term
    " operator " dt:term " output " ot:term " bound " ht:term " norm " et:term : term => do
  let j ← elabTerm jt none
  let r ← elabTerm rt none
  let d ← elabTerm dt none
  let out ← elabTerm ot none
  let h ← elabTerm ht none
  let he ← elabTerm et none
  let ht ← whnf (← inferType h)
  unless ht.isAppOfArity ``Exists 2 do throwError "Expected proved reduced bound"
  let pred := ht.getAppArgs[1]!
  lambdaTelescope pred fun _ body => do
    unless body.isAppOfArity ``And 2 do throwError "Expected nonnegative reduced bound"
    forallTelescopeReducing body.getAppArgs[1]! fun _ inequality => do
      unless inequality.isAppOfArity ``LE.le 4 do
        throwError "Expected proved norm inequality: {inequality}"
      let lhs := inequality.getAppArgs[2]!
      let rhs := inequality.getAppArgs[3]!
      let fn := rhs.getAppArgs.back!
      unless lhs.isAppOfArity ``Norm.norm 3 && fn.isAppOfArity ``Norm.norm 3 do
        throwError "Expected original norms: {lhs}, {fn}"
      let ne := lhs.getAppArgs
      let nf := fn.getAppArgs
      forallTelescopeReducing (← inferType he) fun ps equality => do
        unless ps.size==1 && equality.isAppOfArity ``Eq 3 do
          throwError "Expected original output norm equality"
        let right := equality.getAppArgs[2]!
        unless right.isAppOfArity ``Norm.norm 3 do throwError "Expected physical output norm"
        let nw := right.getAppArgs
        let P ← inferType ps[0]!
        return mkAppN (mkConst ``ReducedCoefficientBound.restrict_by_output_norm
          [← getDecLevel P,← getDecLevel ne[0]!,← getDecLevel nf[0]!,← getDecLevel nw[0]!])
          #[P,ne[0]!,nf[0]!,nw[0]!,ne[1]!,nf[1]!,nw[1]!,j,r,d,out,h,he]

open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open MetricCotangentCodifferentialH1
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




open OriginalK4CoordinateMaps4 CoulombH1KernelReduction4
/-- The previously proved full original H4/H1 d-plus agreement evaluated
at the exact inverse-i coordinate of the original K4 coefficient. -/
abbrev original_K4_dPlus_agreement (κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀) :=
  congrFun (OriginalDPlusH1H4Agreement4.actual_H4_dPlus1_agreement
    C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
      (original_K4_real (g := g) Q σ a₀ b₀ ha₀ hb₀ κ)

/-- The exact physical selected d-plus output on K4 appearing on the right
side of the proved original operator agreement. No new operator is selected. -/
abbrev original_K4_dPlus_L2 :=
  originalK4RightSide% (original_K4_dPlus_agreement
    C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)

/-- The norm of the genuine completed Coulomb output on actual K4 equals
the named selected physical d-plus norm, using the actual scalar kernel law
and the proved H4/H1 agreement with the unchanged original norm structures. -/
abbrev original_K4_coulomb_norm :=
  originalK4OutputNorm%
    (ActualCoulombH1Kernel4.actual_Coulomb_H1_consequences C g q hm hq Q σ a₀ b₀ ha₀ hb₀)
    map (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀
        (original_K4_to_H1 (g := g) Q σ a₀ b₀ ha₀ hb₀ κ))
    zero (CoulombK4H1LowerBound4.actual_K4_delta_zero (g := g) Q σ a₀ b₀ ha₀ hb₀)
    agreement (original_K4_dPlus_agreement C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)

/-- Every literal original K4 coefficient has a controlled original-H1 part
after removing only the actual finite-dimensional H1 Coulomb kernel. The
right side is the selected original d-plus physical L2 norm, with no L2 remainder. -/
abbrev actual_original_K4_reduced_bound :=
  originalK4RestrictBound%
    (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ => original_K4_to_H1 (g := g) Q σ a₀ b₀ ha₀ hb₀ κ)
    reduction (fun x => kernelReduced C g q hm hq Q σ a₀ b₀ ha₀ hb₀ x)
    operator (fun x => ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ x)
    output (original_K4_dPlus_L2 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    bound (exists_kernelReduced_bound C g q hm hq Q σ a₀ b₀ ha₀ hb₀)
    norm (original_K4_coulomb_norm C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
end IndexTheory.Index.OriginalK4ReducedBound4
#print axioms IndexTheory.Index.OriginalK4ReducedBound4.actual_original_K4_reduced_bound
#lint- only unusedArguments simpNF synTaut
