import IndexTheory.Index.CompletedSWResidualCore4
import IndexTheory.Index.ResidualSmoothAgreement
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedCurvatureSmooth4
open Lean Meta Elab Term in
elab "storedResidualAgreement% " analytic:term
    " inclusion " it:term " embedding " et:term " ltwo " lt:term
    " groupV " vgt:term " groupS " sgt:term " reference " rt:term
    " quadratic " qt:term " curvature " ct:term " exterior " tt:term
    " agreeQuadratic " hbt:term " agreeLinear " hdt:term
    " agreeInclusion " hit:term : term => do
  let hquad ← elabTerm analytic none
  let aty ← instantiateMVars (← inferType hquad)
  unless aty.isAppOfArity ``ContDiff 10 do throwError "Expected actual closed quadratic calculus"
  let ng := aty.getAppArgs[6]!
  unless ng.isAppOfArity ``Submodule.normedAddCommGroup 6 do
    throwError "Expected the original inherited submodule norm dictionary"
  let na := ng.getAppArgs
  let Z := na[1]!
  let gz := mkAppN (mkConst ``NormedAddCommGroup.toAddCommGroup [← getDecLevel Z]) #[Z,na[3]!]
  let mZ := na[4]!
  let R := na[5]!
  let i ← elabTerm it none
  let e ← elabTerm et none
  let l ← elabTerm lt none
  let gv ← elabTerm vgt none
  let gs ← elabTerm sgt none
  let V := (← inferType gv).getAppArgs[0]!
  let S := (← inferType gs).getAppArgs[0]!
  let r ← elabTerm rt none
  let q ← elabTerm qt none
  let c ← elabTerm ct none
  let t ← elabTerm tt none
  let hb ← elabTerm hbt none
  let hd ← elabTerm hdt none
  let hi ← elabTerm hit none
  let bty ← instantiateMVars (← inferType hb)
  let dty ← instantiateMVars (← inferType hd)
  unless bty.isAppOfArity ``Eq 3 && dty.isAppOfArity ``Eq 3 do
    throwError "Expected the actual smooth quadratic and completed d-plus equalities"
  let bv := bty.getAppArgs[1]!
  let dv := dty.getAppArgs[1]!
  unless bv.isAppOfArity ``Subtype.val 3 && dv.isAppOfArity ``Subtype.val 3 do
    throwError "Expected literal original submodule projections"
  let b := bv.getAppArgs[2]!
  let d := dv.getAppArgs[2]!
  let rv ← mkAppM ``Subtype.val #[r]
  let hr ← mkEqRefl rv
  return mkAppN
    (mkConst ``ResidualSmoothAgreement.submodule_residual
      [← getDecLevel Z,← getDecLevel V,← getDecLevel S])
    #[Z,V,S,gz,mZ,gv,gs,R,i,e,l,b,r,d,q,c,t,hb,hr,hd,hi]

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

/-- Original smooth comparison, assembled additively before any completed
statement is re-elaborated. Its conclusion has the literal original maps. -/
abbrev curvatureResidualH3_smooth_L2
    (α : SmoothRealOneForm (I := I) (M := M)) (s : PositiveSmoothL2 C g) :=
  Eq.trans
    (storedResidualAgreement%
      ((QuadraticCompletedCalculus4.quadratic_analysis (C := C) g q hm hq ρ a b ha hb).1)
      inclusion ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb).toLinearMap.toAddMonoidHom)
      embedding ((HermitianSectionH3.smoothEmbeddingH3 (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb).toAddMonoidHom)
      ltwo ((HermitianSectionL2.smoothEmbedding (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g)).toLinearMap.toAddMonoidHom)
      groupV ((HermitianSectionL2.l2NormedAddCommGroup (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g)).toAddCommGroup)
      groupS (HermitianSectionL2.smoothL2AddCommGroup (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g))
      reference (SWCurvatureCalculus4.referenceCurvature C g q hm hq ρ a b ha hb)
      quadratic (QuadraticSmoothSection4.polarized C g q hm hq s s)
      curvature (MetricSelfDualSmoothProjection4.projectSection C
        (fromComplexForm C g q hm hq (DeterminantCurvatureDescent4.determinantCurvatureSection C)))
      exterior (SmoothDPlus4.dPlus C g q hm hq α)
      agreeQuadratic ((polarizationH3Closed_spec g q hm hq ρ a b ha hb).1 s s)
      agreeLinear ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
        ρ a b ha hb).choose_spec.2.choose_spec.1.1 α)
      agreeInclusion (HermitianSectionH3.inclusion_smoothEmbedding (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb))
    (ResidualSmoothAgreement.normalized_residual
      (HermitianSectionL2.smoothEmbedding (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g)).toLinearMap.toAddMonoidHom
      (QuadraticSmoothSection4.polarized C g q hm hq s s)
      (QuadraticSmoothSection4.quadratic C g q hm hq s)
      (MetricSelfDualSmoothProjection4.projectSection C
        (fromComplexForm C g q hm hq (DeterminantCurvatureDescent4.determinantCurvatureSection C)))
      (SmoothDPlus4.dPlus C g q hm hq α)
      (DeterminantCurvatureVariation4.positiveCurvature g q hm hq α)
      (QuadraticSmoothSection4.polarized_diagonal C g q hm hq s)
      (DeterminantCurvatureVariation4.positiveCurvature_eq g q hm hq α))

end IndexTheory.Index.CompletedCurvatureSmooth4
#lint- only unusedArguments simpNF synTaut
