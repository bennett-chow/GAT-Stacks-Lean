import IndexTheory.Index.DPlusOnOriginalH1
import IndexTheory.Index.CompletedCoulombH1LowerBound4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OriginalDPlusH1H4Agreement4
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


/-- Smooth commuting law of the genuine H1 extension after the actual
original H4-to-H1 inclusion. -/
abbrev smoothH4_to_dPlus1_L2 (α : SmoothRealOneForm (I := I) (M := M)) :=
  Eq.trans
    (congrArg (DPlusOnOriginalH1.dPlus1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀)
      (MetricCotangentH4Real.realToH1_smooth Q σ a₀ b₀ ha₀ hb₀ α))
    (DPlusOnOriginalH1.dPlus1_smooth C g q hm hq Q σ a₀ b₀ ha₀ hb₀ α)

/-- Equality of the genuine original-H1 d-plus, lowered from actual real H4,
and the previously selected original completed d-plus lowered through its
actual physical H3 inclusion. This follows from full real-H4 smooth density
and the two proved smooth laws, with no change of completion or operator. -/
abbrev actual_H4_dPlus1_agreement :=
  (MetricCotangentH4Real.denseRange_realSmoothH4 Q σ a₀ b₀ ha₀ hb₀).equalizer
    ((DPlusOnOriginalH1.dPlus1 C g q hm hq Q σ a₀ b₀ ha₀ hb₀).continuous.comp
      (MetricCotangentH4Real.realToH1 Q σ a₀ b₀ ha₀ hb₀).continuous)
    (lowerH1OutputContinuous%
      (((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀
        ρ a b ha hb).choose_spec.2.choose).continuous)
      through ((HermitianSectionH3.inclusion (F := C6) (V := (complexCore C).Fiber)
        I g ρ a b ha hb).continuous))
    (funext fun α => (smoothH4_to_dPlus1_L2 C g q hm hq Q σ a₀ b₀ ha₀ hb₀ α).trans
      (CompletedCoulombH1LowerBound4.dPlus_smooth_L2 C g q hm hq ρ a b ha hb
        Q σ a₀ b₀ ha₀ hb₀ α).symm)
end IndexTheory.Index.OriginalDPlusH1H4Agreement4
#print axioms IndexTheory.Index.OriginalDPlusH1H4Agreement4.actual_H4_dPlus1_agreement
#lint- only unusedArguments simpNF synTaut
