import IndexTheory.Index.OriginalK4DPlusKernel4
import IndexTheory.Index.OriginalK4ReducedBound4
import IndexTheory.Index.ActualCoulombH1KernelCharacterization4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualK4KernelEquivalence4

private theorem kernel_iff_of_parts {P S Z W : Type*}
    (s0 : S) (z0 : Z) (w0 : W) (T : P → S) (D : P → Z × W) (L : S → W)
    (hL : L s0 = w0) (hi : Function.Injective L)
    (hz : ∀ p, (D p).1 = z0) (he : ∀ p, (D p).2 = L (T p)) :
    ∀ p, T p = s0 ↔ D p = (z0,w0) := by
  intro p
  constructor
  · intro hp
    exact Prod.ext (hz p) ((he p).trans ((congrArg L hp).trans hL))
  · intro hp
    exact hi ((he p).symm.trans ((congrArg Prod.snd hp).trans hL.symm))

private theorem exact_map_zero {X Y : Type*}
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    (L : X →L[ℝ] Y) : L 0 = 0 := map_zero L

open Lean Meta Elab Term in
elab "originalK4KernelIff% " tt:term " operator " dt:term " lower " lt:term
    " lowerZero " zt:term " injective " it:term " scalar " ht:term " agreement " et:term : term => do
  let t ← elabTerm tt none
  let d ← elabTerm dt none
  let l ← elabTerm lt none
  let zm ← elabTerm zt none
  let hi ← elabTerm it none
  let zmt ← whnf (← inferType zm)
  unless zmt.isAppOfArity ``ContinuousLinearMap 13 do
    throwError "Expected the actual physical lowering map"
  let za := zmt.getAppArgs
  let hz := mkAppN (mkConst ``exact_map_zero [← getDecLevel za[5]!,← getDecLevel za[8]!])
    #[za[5]!,za[8]!,za[6]!,za[7]!,za[11]!,za[9]!,za[10]!,za[12]!,zm]
  let h ← elabTerm ht none
  let he ← elabTerm et none
  let zty ← whnf (← inferType hz)
  unless zty.isAppOfArity ``Eq 3 do throwError "Expected the actual physical lowering zero law"
  let s0 := zty.getAppArgs[1]!.getAppArgs.back!
  let w0 := zty.getAppArgs[2]!
  let S ← inferType s0
  let W ← inferType w0
  forallTelescopeReducing (← inferType h) fun xs body => do
    unless xs.size==1 && body.isAppOfArity ``Eq 3 do
      throwError "Expected the actual scalar K4 kernel law"
    let P ← inferType xs[0]!
    let z0 := body.getAppArgs[2]!
    let Z ← inferType z0
    return mkAppN (mkConst ``kernel_iff_of_parts
      [← getDecLevel P,← getDecLevel S,← getDecLevel Z,← getDecLevel W])
      #[P,S,Z,W,s0,z0,w0,t,d,l,hz,hi,h,he]

open OriginalK4DPlusKernel4 OriginalK4ReducedBound4
open OriginalK4CoordinateMaps4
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
private local instance : NormedSpace ℝ C6 := NormedSpace.restrictScalars ℝ ℂ C6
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



/-- Faithfulness of the actual physical H3-to-L2 lowering on the literal
selected imaginary-self-dual H3 range. No change of the Sobolev carrier occurs. -/
abbrev selected_physical_lower_injective :=
  (HermitianSectionH3.inclusion_injective (F := C6) (V := (complexCore C).Fiber)
    I g ρ a b ha hb).comp
      (show Function.Injective (fun z : HermitianSectionH3ClosedRange.allChartRange
        (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
        MetricTwoFormRange4.imaginarySelfDual => z.1) from Subtype.val_injective)

/-- For a point ALREADY in the literal K4 carrier, selected d-plus vanishing
is equivalent to actual completed H1 Coulomb vanishing of its faithful image.
The reverse implication uses H3-to-L2 faithfulness, not H1-to-K4 regularity. -/
abbrev original_K4_kernel_iff_actual_H1_kernel :=
  originalK4KernelIff%
    (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      original_K4_dPlus C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ κ)
    operator (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀
        (original_K4_to_H1 (g := g) Q σ a₀ b₀ ha₀ hb₀ κ))
    lower (fun x => selected_physical_lower C g ρ a b ha hb x)
    lowerZero (selected_physical_lower C g ρ a b ha hb)
    injective (selected_physical_lower_injective C g ρ a b ha hb)
    scalar (CoulombK4H1LowerBound4.actual_K4_delta_zero (g := g) Q σ a₀ b₀ ha₀ hb₀)
    agreement (original_K4_dPlus_agreement C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
end IndexTheory.Index.ActualK4KernelEquivalence4
#print axioms IndexTheory.Index.ActualK4KernelEquivalence4.original_K4_kernel_iff_actual_H1_kernel
#lint- only unusedArguments simpNF synTaut
