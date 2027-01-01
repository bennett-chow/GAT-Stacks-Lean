import IndexTheory.Index.SpinorQuadraticCompletedRange4
import IndexTheory.Index.QuadraticBilinearCalculus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.QuadraticCompletedCalculus4
open scoped ContDiff
private local instance subspaceModule {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (R : Submodule ℝ Z) : Module ℝ R := Submodule.module' R
private local instance subspaceNormedSpace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (R : Submodule ℝ Z) : NormedSpace ℝ R := Submodule.normedSpace R
private theorem all_analysis {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (R : Submodule ℝ Z)
    (B : X →L[ℝ] X →L[ℝ] R) (hB : ∀ x y, B x y = B y x) :
    ContDiff ℝ ∞ (fun x => B x x) ∧
    (∀ x, HasFDerivAt (fun y => B y y) ((2 : ℝ) • B x) x) ∧
    (∀ x h, B (x+h) (x+h) - B x x - (2 : ℝ) • B x h = B h h) ∧
    (∀ x h, ‖B (x+h) (x+h) - B x x - (2 : ℝ) • B x h‖ ≤ ‖B‖ * ‖h‖ * ‖h‖) ∧
    (∀ x y, ‖B x x-B y y‖ ≤ ‖B‖ * (‖x‖+‖y‖) * ‖x-y‖) :=
  ⟨QuadraticBilinearCalculus.contDiff_diagonal B,
    QuadraticBilinearCalculus.hasFDerivAt_diagonal B hB,
    QuadraticBilinearCalculus.remainder B hB,
    QuadraticBilinearCalculus.norm_remainder_le B hB,
    QuadraticBilinearCalculus.norm_difference_le B⟩
private abbrev chosen_analysis {S X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (R : Submodule ℝ Z)
    (e : S → X) (b : S → S → Z)
    (h : ∃ K : ℝ, 0 ≤ K ∧ ∃! T : X →L[ℝ] X →L[ℝ] R,
      (∀ s t, (T (e s) (e t) : Z) = b s t) ∧ ‖T‖ ≤ K ∧ ∀ x y, T x y = T y x) :=
  all_analysis R h.choose_spec.2.choose h.choose_spec.2.choose_spec.1.2.2
open QuadraticH3Completion4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- All genuine completed quadratic calculus on the original H4 and inherited closed H3 range. -/
abbrev quadratic_analysis :=
  @chosen_analysis (PositiveSmoothL2 C g) _ _
    (QuadraticAmbientStructure4.inputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.inputRealNormedSpace g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputRealNormedSpace g ρ a b ha hb)
    (HermitianSectionH3ClosedRange.allChartRange (F := MetricComplexTwoForm4.C6)
      (V := (MetricComplexTwoForm4.complexCore C).Fiber) I g ρ a b ha hb
      MetricTwoFormRange4.imaginarySelfDual)
    (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb)
    (fun s t => QuadraticH3Completion4.smoothPolarizationH3 g q hm hq ρ a b ha hb s t)
    (QuadraticCompletedRange4.exists_unique_closedPolarizationH3 (C := C) g q hm hq ρ a b ha hb)
end IndexTheory.Index.Spin4.QuadraticCompletedCalculus4
