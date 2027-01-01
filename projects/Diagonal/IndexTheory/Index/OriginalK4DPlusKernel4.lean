import IndexTheory.Index.OriginalK4CoordinateMaps4
import IndexTheory.Index.FiniteKernelTransfer
import IndexTheory.Index.OriginalDPlusH1H4Agreement4
import IndexTheory.Index.CoulombK4H1LowerBound4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalK4DPlusKernel4

private theorem kernel_of_parts {P S Z W : Type*}
    (s0 : S) (z0 : Z) (w0 : W) (T : P → S) (D : P → Z × W) (L : S → W)
    (hL : L s0 = w0) (hz : ∀ p, (D p).1 = z0)
    (he : ∀ p, (D p).2 = L (T p)) :
    ∀ p, T p = s0 → D p = (z0,w0) := by
  intro p hp
  exact Prod.ext (hz p) ((he p).trans ((congrArg L hp).trans hL))

private theorem exact_map_zero {X Y : Type*}
    [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]
    (L : X →L[ℝ] Y) : L 0 = 0 := map_zero L

open Lean Meta Elab Term in
elab "originalK4KernelMap% " tt:term " operator " dt:term " lower " lt:term
    " lowerZero " zt:term " scalar " ht:term " agreement " et:term : term => do
  let t ← elabTerm tt none
  let d ← elabTerm dt none
  let l ← elabTerm lt none
  let zm ← elabTerm zt none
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
    return mkAppN (mkConst ``kernel_of_parts
      [← getDecLevel P,← getDecLevel S,← getDecLevel Z,← getDecLevel W])
      #[P,S,Z,W,s0,z0,w0,t,d,l,hz,h,he]

private theorem continuous_transfer {P E Z W : Type*}
    [TopologicalSpace P] [AddCommMonoid P] [Module ℝ P]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace Z] [AddCommMonoid Z] [Module ℝ Z]
    [TopologicalSpace W] [AddCommMonoid W] [Module ℝ W]
    (D : P →L[ℝ] Z) (T : E →L[ℝ] W) (J : P →L[ℝ] E)
    (hJ : Function.Injective J) (h : ∀ p, D p = 0 → T (J p) = 0)
    (hfin : Module.Finite ℝ T.ker) : Module.Finite ℝ D.ker := by
  let := hfin
  exact FiniteKernelTransfer.of_injective_kernel_map
    D.toLinearMap T.toLinearMap J.toLinearMap hJ h

open Lean Meta Elab Term in
elab "originalK4Finite% " dt:term " operator " tt:term " coordinates " jt:term
    " injective " it:term " kernel " kt:term " finite " ft:term : term => do
  let d ← elabTerm dt none
  let t ← elabTerm tt none
  let j ← elabTerm jt none
  let hi ← elabTerm it none
  let hk ← elabTerm kt none
  let hf ← elabTerm ft none
  let dty ← whnf (← inferType d)
  let tty ← whnf (← inferType t)
  unless dty.isAppOfArity ``ContinuousLinearMap 13 &&
      tty.isAppOfArity ``ContinuousLinearMap 13 do
    throwError "Expected the unchanged original K4 and H1 operators"
  let a := dty.getAppArgs
  let b := tty.getAppArgs
  return mkAppN (mkConst ``continuous_transfer
    [← getDecLevel a[5]!,← getDecLevel b[5]!,← getDecLevel a[8]!,← getDecLevel b[8]!])
    #[a[5]!,b[5]!,a[8]!,b[8]!,a[6]!,a[7]!,a[11]!,b[6]!,b[7]!,b[11]!,
      a[9]!,a[10]!,a[12]!,b[9]!,b[10]!,b[12]!,d,t,j,hi,hk,hf]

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



/-- Faithfulness uses the existing original H4-to-H1 injection and inverse-i
isometry, without a new norm or completion. -/
abbrev original_K4_to_H1_injective :=
  (MetricCotangentH4Real.realToH1_injective Q σ a₀ b₀ ha₀ hb₀).comp
    ((MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm.injective.comp
      (show Function.Injective (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ => κ.1) from
        Subtype.val_injective))

/-- The original physical H3-to-L2 lowering restricted to the unchanged
selected imaginary-self-dual H3 closed range. -/
abbrev selected_physical_lower :=
  originalK4Compose%
    ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
      I g ρ a b ha hb).restrictScalars ℝ)
    after (HermitianSectionH3ClosedRange.allChartRange
      (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb
      MetricTwoFormRange4.imaginarySelfDual).subtypeL

/-- The actual selected H4 d-plus kernel maps into the proved finite H1
Coulomb kernel by the actual scalar kernel law and original operator agreement. -/
abbrev selected_kernel_maps :=
  originalK4KernelMap%
    (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      original_K4_dPlus C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀ κ)
    operator (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀
        (original_K4_to_H1 (g := g) Q σ a₀ b₀ ha₀ hb₀ κ))
    lower (fun x => selected_physical_lower C g ρ a b ha hb x)
    lowerZero (selected_physical_lower C g ρ a b ha hb)
    scalar (CoulombK4H1LowerBound4.actual_K4_delta_zero (g := g) Q σ a₀ b₀ ha₀ hb₀)
    agreement (fun κ : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
      congrFun (OriginalDPlusH1H4Agreement4.actual_H4_dPlus1_agreement
        C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
        (original_K4_real (g := g) Q σ a₀ b₀ ha₀ hb₀ κ))

/-- The kernel of the selected original d-plus on the literal original K4
carrier is finite dimensional. This is an algebraic consequence of its
faithful map into the actual finite H1 kernel; no H4 regularity gain,
kernel vanishing, surjectivity, or T3 inverse is assumed. -/
abbrev finiteDimensional_selected_original_K4_kernel :=
  originalK4Finite%
    (original_K4_dPlus C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    operator (ActualCoulombH1Kernel4.coulomb1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀)
    coordinates (original_K4_to_H1 (g := g) Q σ a₀ b₀ ha₀ hb₀)
    injective (original_K4_to_H1_injective (g := g) Q σ a₀ b₀ ha₀ hb₀)
    kernel (selected_kernel_maps C g q hm hq ρ a b ha hb Q σ a₀ b₀ ha₀ hb₀)
    finite (ActualCoulombH1Kernel4.finiteDimensional_actual_Coulomb_kernel
      C g q hm hq Q σ a₀ b₀ ha₀ hb₀)
end IndexTheory.Index.OriginalK4DPlusKernel4
#print axioms IndexTheory.Index.OriginalK4DPlusKernel4.finiteDimensional_selected_original_K4_kernel
#lint- only unusedArguments simpNF synTaut
