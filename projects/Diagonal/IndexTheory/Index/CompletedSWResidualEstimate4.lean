import IndexTheory.Index.CompletedSWResidualCore4
import IndexTheory.Index.CompletedPositiveDiracSmooth4
import IndexTheory.Index.CompletedCurvatureSmooth4
import IndexTheory.Index.ResidualBoundCompletion
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedSWSpinorBound4
open scoped ContDiff
private theorem original_continuous {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : A → B) (h : ContDiff ℝ ∞ f) : Continuous f := h.continuous
open Lean Meta Elab Term in
elab "originalContinuous% " ht:term : term => do
  let h ← elabTerm ht none
  let ty ← instantiateMVars (← inferType h)
  unless ty.isAppOfArity ``ContDiff 10 do throwError "Expected original joint calculus"
  let a := ty.getAppArgs
  return mkAppN (mkConst ``original_continuous [← getDecLevel a[2]!,← getDecLevel a[5]!])
    #[a[2]!,a[5]!,a[3]!,a[4]!,a[6]!,a[7]!,a[9]!,h]

private theorem lower_original_continuous {X Z V : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace V]
    (p : Z → Prop) (f : X → Subtype p) (i : Z → V)
    (hf : Continuous f) (hi : Continuous i) :
    Continuous (fun x => i (f x).1) := hi.comp (continuous_subtype_val.comp hf)
open Lean Meta Elab Term in
elab "lowerOriginalContinuous% " ft:term " through " it:term : term => do
  let hf ← elabTerm ft none
  let hi ← elabTerm it none
  let fty ← instantiateMVars (← inferType hf)
  let ity ← instantiateMVars (← inferType hi)
  unless fty.isAppOfArity ``Continuous 5 && ity.isAppOfArity ``Continuous 5 do
    throwError "Expected the two actual original continuity statements"
  let a := fty.getAppArgs
  let b := ity.getAppArgs
  let R ← whnf a[1]!
  unless R.isAppOfArity ``Subtype 2 do throwError "Expected the original closed submodule carrier"
  return mkAppN (mkConst ``lower_original_continuous
    [← getDecLevel a[0]!,← getDecLevel b[0]!,← getDecLevel b[1]!])
    #[a[0]!,b[0]!,b[1]!,a[2]!,b[2]!,b[3]!,R.getAppArgs[1]!,a[4]!,b[4]!,hf,hi]

open Lean Meta Elab Term in
elab "jointOriginalNorm% " kind:ident " from " ht:term : term => do
  let h ← elabTerm ht none
  let ty ← instantiateMVars (← inferType h)
  unless ty.isAppOfArity ``ContDiff 10 do throwError "Expected original joint calculus"
  let args := ty.getAppArgs
  if kind.getId == `output then return args[6]!
  let ps := args[3]!.getAppArgs
  if kind.getId == `coefficient then return ps[2]!
  if kind.getId == `spinor then return ps[3]!
  throwError "Expected coefficient, spinor or output"
open Lean Meta Elab Term in
elab "completeOriginalResidual% " hat:term ", " het:term
    " continuous " hit:term ", " hdt:term ", " hft:term
    " spaces " nvt:term ", " nwt:term ", " nzt:term
    " smooth " hi₀t:term ", " hd₀t:term ", " hf₀t:term
    " scalar " kt:term " energy " hst:term : term => do
  let hA ← elabTerm hat none
  let hE ← elabTerm het none
  let hi ← elabTerm hit none
  let hd ← elabTerm hdt none
  let hf ← elabTerm hft none
  let nv ← elabTerm nvt none
  let nw ← elabTerm nwt none
  let nz ← elabTerm nzt none
  let hi₀ ← elabTerm hi₀t none
  let hd₀ ← elabTerm hd₀t none
  let hf₀ ← elabTerm hf₀t none
  let K ← elabTerm kt none
  let hs ← elabTerm hst none
  let aty ← instantiateMVars (← inferType hA)
  let ety ← instantiateMVars (← inferType hE)
  unless aty.isAppOfArity ``DenseRange 4 && ety.isAppOfArity ``DenseRange 4 do
    throwError "Expected the original full-coefficient and spinor density theorems"
  let ad := aty.getAppArgs
  let ed := ety.getAppArgs
  let ci ← instantiateMVars (← inferType hi)
  let cd ← instantiateMVars (← inferType hd)
  let cf ← instantiateMVars (← inferType hf)
  unless ci.isAppOfArity ``Continuous 5 && cd.isAppOfArity ``Continuous 5 &&
      cf.isAppOfArity ``Continuous 5 do
    throwError "Expected original physical-L2 continuity proofs"
  let iv := ci.getAppArgs
  let dv := cd.getAppArgs
  let fv := cf.getAppArgs
  let A := ad[0]!
  let E := ed[0]!
  let S := ad[2]!
  let T := ed[2]!
  let V := iv[1]!
  let W := dv[1]!
  let Z := fv[1]!
  let rhsFunction := fun (h : Expr) (count : Nat) => do
    forallBoundedTelescope (← inferType h) (some count) fun xs result => do
      unless xs.size==count && result.isAppOfArity ``Eq 3 do
        throwError "Expected the original smooth commuting equality"
      mkLambdaFVars xs result.getAppArgs[2]!
  let i₀ ← rhsFunction hi₀ 1
  let d₀ ← rhsFunction hd₀ 2
  let f₀ ← rhsFunction hf₀ 2
  let idW ← withLocalDeclD `w W fun w => mkLambdaFVars #[w] w
  let idZ ← withLocalDeclD `z Z fun z => mkLambdaFVars #[z] z
  let args := #[A,E,W,Z,V,W,Z,S,T,ad[1]!,ed[1]!,nv,nw,nz,
    ad[3]!,ed[3]!,hA,hE,iv[4]!,dv[4]!,fv[4]!,idW,idZ,hi,hd,hf,
    i₀,d₀,f₀,hi₀,hd₀,hf₀,K,hs]
  return mkAppN (mkConst ``ResidualBoundCompletion.from_smooth_agreements
    [← getDecLevel A,← getDecLevel E,← getDecLevel W,← getDecLevel Z,
      ← getDecLevel V,← getDecLevel W,← getDecLevel Z,← getDecLevel S,← getDecLevel T]) args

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

/-- The actual completed residual estimate, by full real-coefficient and
spinor smooth density with the genuine original smooth commuting squares. -/
abbrev completed_residual_bound
    (S : ℝ) (hS : ∀ x, -S ≤ metricScalarAt g x / 4) :=
  completeOriginalResidual%
    (MetricCotangentH4Real.denseRange_realSmoothH4 Q σ a₀ b₀ ha₀ hb₀),
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    continuous
      ((HermitianSectionH4.inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g ρ a b ha hb).continuous),
      ((HermitianSectionH3.inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g ρ a b ha hb).continuous.comp
        (originalContinuous% ((InferredJointAffine4.positive_joint_calculus
          Q σ a₀ b₀ ha₀ hb₀ q hm hq ρ a b ha hb).1))),
      (lowerOriginalContinuous%
        (continuous_curvatureResidualH3 C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
        through ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
          I g ρ a b ha hb).continuous))
    spaces
      (HermitianSectionL2.l2NormedAddCommGroup (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I (riemannianVolumeMeasure I M g)),
      (HermitianSectionL2.l2NormedAddCommGroup (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I (riemannianVolumeMeasure I M g)),
      (HermitianSectionL2.l2NormedAddCommGroup (F := C6) (V := (complexCore C).Fiber)
        I (riemannianVolumeMeasure I M g))
    smooth
      (HermitianSectionH4.inclusion_smoothEmbedding (F := positiveSpinors)
        (V := C.positiveCore.Fiber) I g ρ a b ha hb),
      (CompletedPositiveDiracSmooth4.positive_named_smooth_L2 C g q hm hq ρ a b ha hb
        Q σ a₀ b₀ ha₀ hb₀),
      (CompletedCurvatureSmooth4.curvatureResidualH3_smooth_L2 C g q hm hq ρ a b ha hb
        Q σ a₀ b₀ ha₀ hb₀)
    scalar ((2*S+1)^2 * (riemannianVolumeMeasure I M g).real univ)
    energy (SmoothSWSpinorCoercivity4.smooth_residual_bound g q hm hq S hS)
end IndexTheory.Index.CompletedSWSpinorBound4
#lint- only unusedArguments simpNF synTaut
