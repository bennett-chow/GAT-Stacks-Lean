import IndexTheory.Index.SmoothSWSpinorCoercivity4
import IndexTheory.Index.ResidualBoundDenseExtension
import IndexTheory.Index.SWCurvatureCalculus4
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CompletedSWSpinorBound4
private def actualResidual {A E R : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (B : E →L[ℝ] E →L[ℝ] R) (D : A →L[ℝ] R) (r : R)
    (α : A) (s : E) : R := B s s - (r+D α)

private theorem actualResidual_continuous {A E R : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (B : E →L[ℝ] E →L[ℝ] R) (D : A →L[ℝ] R) (r : R) :
    Continuous (fun p : A × E => actualResidual B D r p.1 p.2) :=
  ((B.continuous.comp continuous_snd).clm_apply continuous_snd).sub
    (continuous_const.add (D.continuous.comp continuous_fst))

private def actualAffineResidual {A E R : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (B : E →L[ℝ] E →L[ℝ] R) (D : A →L[ℝ] R) (r : R)
    (β α : A) (s : E) : R := B s s - ((r+D β)+D α)

private theorem actualResidual_add {A E R : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    (B : E →L[ℝ] E →L[ℝ] R) (D : A →L[ℝ] R) (r : R)
    (β α : A) (s : E) :
    actualResidual B D r (β+α) s = actualAffineResidual B D r β α s := by
  simp only [actualResidual,actualAffineResidual,map_add,add_assoc]

/- Assemble the ordinary residual map with the exact structures stored in the
actual selected completed operators; no alternate carrier or norm is created. -/
open Lean Meta Elab Term in
elab "storedPhysicalResidual% " mode:ident " quadratic " bt:term
    " linear " dt:term " reference " rt:term " analysis " qt:term : term => do
  let B ← elabTerm bt none
  let D ← elabTerm dt none
  let r ← elabTerm rt none
  let hq ← elabTerm qt none
  let qty ← instantiateMVars (← inferType hq)
  unless qty.isAppOfArity ``ContDiff 10 do
    throwError "Expected the actual closed quadratic calculus"
  let qa := qty.getAppArgs
  let bty ← instantiateMVars (← inferType B)
  let dty ← instantiateMVars (← inferType D)
  unless bty.isAppOfArity ``ContinuousLinearMap 13 &&
      dty.isAppOfArity ``ContinuousLinearMap 13 do
    throwError "Expected the selected actual continuous linear operators"
  let ba := bty.getAppArgs
  let da := dty.getAppArgs
  let A := da[5]!
  let E := ba[5]!
  let R := da[8]!
  let na := da[7]!.getAppArgs[1]!.getAppArgs[1]!
  let sa := da[11]!.getAppArgs[4]!
  let ne := ba[7]!.getAppArgs[1]!.getAppArgs[1]!
  let se := ba[11]!.getAppArgs[4]!
  let nr := qa[6]!
  let sr := qa[7]!
  let ua ← getDecLevel A
  let ue ← getDecLevel E
  let ur ← getDecLevel R
  let name ← if mode.getId == `map then pure ``actualResidual
    else if mode.getId == `continuous then pure ``actualResidual_continuous
    else if mode.getId == `affine then pure ``actualAffineResidual
    else if mode.getId == `add then pure ``actualResidual_add
    else throwError "Expected map, continuous, affine or add mode"
  return mkAppN (mkConst name [ua,ue,ur]) #[A,E,R,na,sa,ne,se,nr,sr,B,D,r]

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
local notation "R3" => allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb imaginarySelfDual

-- Infer the types directly from the exact exported dictionaries. These are
-- the original structures; avoiding a second expected-type elaboration keeps
-- the nested graph-completion instances from expanding repeatedly.
private abbrev coefficientAmbientNG :=
  (completedRealH4Dict% complexH4NormedAddCommGroup) Q σ a₀ b₀ ha₀ hb₀
attribute [local instance] coefficientAmbientNG

private abbrev coefficientAmbientModule :=
  (completedRealH4Dict% complexH4RealModule) Q σ a₀ b₀ ha₀ hb₀
attribute [local instance] coefficientAmbientModule

private abbrev coefficientNG :=
  @Submodule.normedAddCommGroup ℝ (MetricCotangentH4Real.ComplexH4 Q σ a₀ b₀ ha₀ hb₀) _
    ((completedRealH4Dict% complexH4NormedAddCommGroup) Q σ a₀ b₀ ha₀ hb₀)
    ((completedRealH4Dict% complexH4RealModule) Q σ a₀ b₀ ha₀ hb₀) A4
attribute [local instance] coefficientNG

private abbrev coefficientModule := Submodule.module A4
attribute [local instance] coefficientModule

private abbrev positiveNG :=
  QuadraticAmbientStructure4.inputNormedAddCommGroup (C := C) g ρ a b ha hb
attribute [local instance] positiveNG

private abbrev exteriorNG :=
  QuadraticAmbientStructure4.outputNormedAddCommGroup (C := C) g ρ a b ha hb
attribute [local instance] exteriorNG

private abbrev exteriorModule :=
  (quadraticOriginalDict% outputRealModule) g ρ a b ha hb
attribute [local instance] exteriorModule

/-- The actual selected closed quadratic minus the genuine reference plus
completed physical-i d-plus curvature, on the original full coefficient space. -/
def curvatureResidualH3 :=
  storedPhysicalResidual% map
    quadratic (polarizationH3Closed g q hm hq ρ a b ha hb)
    linear ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
      ρ a b ha hb).choose_spec.2.choose)
    reference (SWCurvatureCalculus4.referenceCurvature C g q hm hq ρ a b ha hb)
    analysis ((QuadraticCompletedCalculus4.quadratic_analysis (C := C) g q hm hq ρ a b ha hb).1)

/-- Joint continuity with the exact original product and closed-range structures. -/
abbrev continuous_curvatureResidualH3 :=
  storedPhysicalResidual% continuous
    quadratic (polarizationH3Closed g q hm hq ρ a b ha hb)
    linear ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
      ρ a b ha hb).choose_spec.2.choose)
    reference (SWCurvatureCalculus4.referenceCurvature C g q hm hq ρ a b ha hb)
    analysis ((QuadraticCompletedCalculus4.quadratic_analysis (C := C) g q hm hq ρ a b ha hb).1)

/-- The same selected residual with its actual affine coefficient split. -/
abbrev affineCurvatureResidualH3 :=
  storedPhysicalResidual% affine
    quadratic (polarizationH3Closed g q hm hq ρ a b ha hb)
    linear ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
      ρ a b ha hb).choose_spec.2.choose)
    reference (SWCurvatureCalculus4.referenceCurvature C g q hm hq ρ a b ha hb)
    analysis ((QuadraticCompletedCalculus4.quadratic_analysis (C := C) g q hm hq ρ a b ha hb).1)

/-- Additivity of the SAME completed d-plus gives the exact affine split. -/
abbrev curvatureResidualH3_add :=
  storedPhysicalResidual% add
    quadratic (polarizationH3Closed g q hm hq ρ a b ha hb)
    linear ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
      ρ a b ha hb).choose_spec.2.choose)
    reference (SWCurvatureCalculus4.referenceCurvature C g q hm hq ρ a b ha hb)
    analysis ((QuadraticCompletedCalculus4.quadratic_analysis (C := C) g q hm hq ρ a b ha hb).1)


end IndexTheory.Index.CompletedSWSpinorBound4
#lint- only unusedArguments simpNF synTaut
