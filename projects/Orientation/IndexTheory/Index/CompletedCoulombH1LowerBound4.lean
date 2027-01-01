import IndexTheory.Index.DenseFirstOrderBound
import IndexTheory.Index.ActualCoulombH1LowerBound4
import IndexTheory.Index.CompletedDPlus4
import IndexTheory.Index.MetricCotangentCodifferentialH1
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedCoulombH1LowerBound4

open Lean Meta Elab Term in
elab "lowerH1OutputContinuous% " ft:term " through " it:term : term => do
  let hf ← elabTerm ft none
  let hi ← elabTerm it none
  let fty ← instantiateMVars (← inferType hf)
  let ity ← instantiateMVars (← inferType hi)
  unless fty.isAppOfArity ``Continuous 5 && ity.isAppOfArity ``Continuous 5 do
    throwError "Expected original operator and inclusion continuity"
  let a := fty.getAppArgs
  let b := ity.getAppArgs
  let R ← whnf a[1]!
  unless R.isAppOfArity ``Subtype 2 do throwError "Expected the original closed-range subtype"
  return mkAppN (mkConst ``DenseFirstOrderBound.lower_subtype_continuous
    [← getDecLevel a[0]!,← getDecLevel b[0]!,← getDecLevel b[1]!])
    #[a[0]!,b[0]!,b[1]!,a[2]!,b[2]!,b[3]!,R.getAppArgs[1]!,a[4]!,b[4]!,hf,hi]

open Lean Meta Elab Term in
elab "completeOriginalFirstOrder% " het:term
    " continuous " hrt:term ", " hδt:term ", " hdt:term ", " hit:term
    " spaces " nyt:term ", " nzt:term ", " nwt:term ", " nvt:term
    " smooth " hret:term ", " hδet:term ", " hdet:term ", " hiet:term
    " estimate " hbt:term : term => do
  let he ← elabTerm het none
  let hr ← elabTerm hrt none
  let hδ ← elabTerm hδt none
  let hd ← elabTerm hdt none
  let hi ← elabTerm hit none
  let ny ← elabTerm nyt none
  let nz ← elabTerm nzt none
  let nw ← elabTerm nwt none
  let nv ← elabTerm nvt none
  let hre ← elabTerm hret none
  let hδe ← elabTerm hδet none
  let hde ← elabTerm hdet none
  let hie ← elabTerm hiet none
  let hb ← elabTerm hbt none
  let ety ← instantiateMVars (← inferType he)
  unless ety.isAppOfArity ``DenseRange 4 do throwError "Expected original full real-H4 smooth density"
  let ea := ety.getAppArgs
  let continuousArgs := fun (h : Expr) => do
    let ty ← instantiateMVars (← inferType h)
    unless ty.isAppOfArity ``Continuous 5 do throwError "Expected original map continuity"
    pure ty.getAppArgs
  let ra ← continuousArgs hr
  let δa ← continuousArgs hδ
  let da ← continuousArgs hd
  let ia ← continuousArgs hi
  let rhsFunction := fun (h : Expr) => do
    forallBoundedTelescope (← inferType h) (some 1) fun xs result => do
      unless xs.size==1 && result.isAppOfArity ``Eq 3 do
        throwError "Expected one original smooth commuting equality"
      mkLambdaFVars xs result.getAppArgs[2]!
  let r₀ ← rhsFunction hre
  let δ₀ ← rhsFunction hδe
  let d₀ ← rhsFunction hde
  let i₀ ← rhsFunction hie
  let A := ea[2]!
  let X := ea[0]!
  let Y := ra[1]!
  let Z := δa[1]!
  let W := da[1]!
  let V := ia[1]!
  return mkAppN (mkConst ``DenseFirstOrderBound.from_smooth_agreements
    [← getDecLevel A,← getDecLevel X,← getDecLevel Y,← getDecLevel Z,
      ← getDecLevel W,← getDecLevel V])
    #[A,X,Y,Z,W,V,ea[1]!,ny,nz,nw,nv,ea[3]!,he,
      ra[4]!,δa[4]!,da[4]!,ia[4]!,hr,hδ,hd,hi,r₀,δ₀,d₀,i₀,hre,hδe,hde,hie,hb]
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


/-- The actual selected completed physical d-plus has its original L2 smooth law. -/
abbrev dPlus_smooth_L2 (α : SmoothRealOneForm (I := I) (M := M)) :=
  Eq.trans
    (congrArg (HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb)
      ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
        ρ a b ha hb).choose_spec.2.choose_spec.1.1 α))
    (HermitianSectionH3.inclusion_smoothEmbedding (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb (SmoothDPlus4.dPlus C g q hm hq α))

/-- The actual codifferential of the lowered original real H4 coefficient
agrees with the original smooth scalar L2 operator. -/
abbrev delta_smooth_L2 (α : SmoothRealOneForm (I := I) (M := M)) :=
  Eq.trans
    (congrArg (delta1 Q σ a₀ b₀ ha₀ hb₀)
      (MetricCotangentH4Real.realToH1_smooth Q σ a₀ b₀ ha₀ hb₀ α))
    (delta1_smooth Q σ a₀ b₀ ha₀ hb₀ α)

/-- The global actual lower estimate extends by full real-H4 smooth density
to the SAME original H1 norm and the SELECTED original completed d-plus.
Only finite H4-to-H1 continuity is used; no H4 norm bound is assumed. -/
abbrev actual_completed_H1_lower_bound :=
  completeOriginalFirstOrder%
    (MetricCotangentH4Real.denseRange_realSmoothH4 Q σ a₀ b₀ ha₀ hb₀)
    continuous
      ((MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀).continuous),
      ((delta1 Q σ a₀ b₀ ha₀ hb₀).continuous.comp
        (MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀).continuous),
      (lowerH1OutputContinuous%
        (((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
          ρ a b ha hb).choose_spec.2.choose).continuous)
        through ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
          I g ρ a b ha hb).continuous)),
      ((MetricCotangentH4Real.realInclusion Q σ a₀ b₀ ha₀ hb₀).continuous)
    spaces
      (inferInstance : NormedAddCommGroup (MetricCotangentH1Real.realH1Subspace Q σ a₀ b₀ ha₀ hb₀)),
      (inferInstance : NormedAddCommGroup (Lp ℝ 2 (riemannianVolumeMeasure I M g))),
      (HermitianSectionL2.l2NormedAddCommGroup (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g)),
      (inferInstance : NormedAddCommGroup (MetricCotangentL2Real.realSubspace Q))
    smooth
      (MetricCotangentH4Real.realToH1_smooth Q σ a₀ b₀ ha₀ hb₀),
      (delta_smooth_L2 (g := g) Q σ a₀ b₀ ha₀ hb₀),
      (dPlus_smooth_L2 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀),
      (MetricCotangentH4Real.realInclusion_smooth Q σ a₀ b₀ ha₀ hb₀)
    estimate (ActualCoulombH1LowerBound4.exists_actual_original_H1_lower_bound
      C g q hm hq Q σ a₀ b₀ ha₀ hb₀)

end IndexTheory.Index.CompletedCoulombH1LowerBound4
#lint- only unusedArguments simpNF synTaut
