import IndexTheory.Index.ActualCoulombH1Kernel4
import IndexTheory.Index.OriginalDPlusH1H4Agreement4
import IndexTheory.Index.CoulombK4H1LowerBound4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalK4CoordinateMaps4

-- Same generic inverse-restriction construction as UniversalDirac4, applied
-- with the exact inherited structures stored in the existing isometry.
private def inverse_restrict {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    [Module ℝ X] [Module ℝ Y]
    (e : X ≃ₗᵢ[ℝ] Y) (P : Submodule ℝ Y) :=
  e.symm.toLinearIsometry.toContinuousLinearMap.comp P.subtypeL

open Lean Meta Elab Term in
elab "originalK4Inverse% " et:term " on " pt:term : term => do
  let e ← elabTerm et none
  let p ← elabTerm pt none
  let ty ← whnf (← inferType e)
  unless ty.isAppOfArity ``LinearIsometryEquiv 14 do
    throwError "Expected the actual original inverse-i isometry"
  let a := ty.getAppArgs
  return mkAppN (mkConst ``inverse_restrict [← getDecLevel a[8]!,← getDecLevel a[9]!])
    #[a[8]!,a[9]!,a[10]!,a[11]!,a[12]!,a[13]!,e,p]
private def compose {P E Z : Type*}
    [TopologicalSpace P] [AddCommMonoid P] [Module ℝ P]
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace Z] [AddCommMonoid Z] [Module ℝ Z]
    (T : E →L[ℝ] Z) (J : P →L[ℝ] E) := T.comp J

open Lean Meta Elab Term in
elab "originalK4Compose% " ft:term " after " gt:term : term => do
  let f ← elabTerm ft none
  let g ← elabTerm gt none
  let tf ← whnf (← inferType f)
  let tg ← whnf (← inferType g)
  unless tf.isAppOfArity ``ContinuousLinearMap 13 && tg.isAppOfArity ``ContinuousLinearMap 13 do
    throwError "Expected the two actual original continuous linear maps"
  let a := tf.getAppArgs
  let b := tg.getAppArgs
  return mkAppN (mkConst ``compose [← getDecLevel b[5]!,← getDecLevel a[5]!,← getDecLevel a[8]!])
    #[b[5]!,a[5]!,a[8]!,b[6]!,b[7]!,b[11]!,a[6]!,a[7]!,a[11]!,a[9]!,a[10]!,a[12]!,f,g]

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



/-- The exact original real-coordinate inclusion of the literal K4 carrier. -/
abbrev original_K4_real :=
  originalK4Inverse% (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀)
    on (ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀)

/-- The selected original completed d-plus restricted to the actual K4
carrier, with its unchanged original H3 closed-range codomain. -/
abbrev original_K4_dPlus :=
  originalK4Compose%
    ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
      ρ a b ha hb).choose_spec.2.choose)
    after (original_K4_real (g := g) Q σ a₀ b₀ ha₀ hb₀)

/-- The existing original real H1 coordinate map restricted to K4. -/
abbrev original_K4_to_H1 :=
  originalK4Compose% (ProCoulomb4.realCoordinateH1 Q σ a₀ b₀ ha₀ hb₀)
    after (ProCoulomb4.K4Inclusion Q σ a₀ b₀ ha₀ hb₀)

end IndexTheory.Index.OriginalK4CoordinateMaps4
#lint- only unusedArguments simpNF synTaut
