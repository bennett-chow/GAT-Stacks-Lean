import IndexTheory.Index.SpinorQuadraticAmbientStructure4
import IndexTheory.Index.SpinorQuadraticSmoothRange4
import IndexTheory.Index.ClosedBilinearRange
import Lean
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.QuadraticCompletedRange4
private local instance subspaceModule {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (R : Submodule ℝ Z) : Module ℝ R := Submodule.module' R
private local instance subspaceNormedSpace {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (R : Submodule ℝ Z) : NormedSpace ℝ R := Submodule.normedSpace R

private theorem closed_symmetric_completion {S X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] (X →L[ℝ] Z)) (hBs : ∀ x y, B x y = B y x)
    (e : S → X) (he : DenseRange e)
    (b : S → S → Z) (hBa : ∀ s t, B (e s) (e t) = b s t)
    (R : Submodule ℝ Z) (hR : IsClosed (R : Set Z))
    (hb : ∀ s t, b s t ∈ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃! T : X →L[ℝ] (X →L[ℝ] R),
      (∀ s t, (T (e s) (e t) : Z) = b s t) ∧ ‖T‖ ≤ K ∧ ∀ x y, T x y = T y x := by
  have hr : ∀ x y, B x y ∈ R := ClosedBilinearRange.mem_of_dense e e he he B R hR
    (fun s t => (hBa s t).symm ▸ hb s t)
  let T := ClosedBilinearRange.restrict B R hr
  refine ⟨‖B‖,norm_nonneg B,T,⟨?_,?_,?_⟩,?_⟩
  · exact hBa
  · exact ClosedBilinearRange.norm_restrict_le B R hr
  · intro x y
    exact Subtype.ext (hBs x y)
  · intro U hU
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    exact isClosed_property2 (p := fun x y => U x y = T x y) he (isClosed_eq U.continuous₂ T.continuous₂)
      (fun s t => Subtype.ext ((hU.1 s t).trans (hBa s t).symm)) x y

open QuadraticH3Completion4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart DifferentialGeometry.Integral.Measure
open MetricComplexTwoForm4 QuadraticPolarization4 QuadraticSmoothSection4
open HermitianSectionChartL2 HermitianSectionL2 WeakDirac4
open HermitianSectionH3ClosedRange MetricTwoFormRange4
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

/-- The genuine actual H4 quadratic polarization has a unique bounded symmetric
real-bilinear completion into the closed all-admissible-chart imaginary
self-dual subspace of the SAME original metric C6 H3. No product, range or
regularity premise is supplied. Intrinsic Hodge calibration is separate. -/
-- Public wrappers reuse the exact inherited structures of the FULL ambient
-- completion. Their frozen source-bound provenance is recorded separately.
abbrev exists_unique_closedPolarizationH3 :=
  @closed_symmetric_completion
    (PositiveSmoothL2 C g)
    _ _
    (QuadraticAmbientStructure4.inputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.inputRealNormedSpace g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputNormedAddCommGroup g ρ a b ha hb)
    (QuadraticAmbientStructure4.outputRealNormedSpace g ρ a b ha hb)
    (QuadraticAmbientSelection4.polarizationH3 (C := C) g q hm hq ρ a b ha hb)
    (QuadraticAmbientSelection4.polarizationH3_spec (C := C) g q hm hq ρ a b ha hb).2.2
    (HermitianSectionH4.smoothEmbeddingH4 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a b ha hb)
    (HermitianSectionH4.denseRange_smoothEmbeddingH4 (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g ρ a b ha hb)
    (fun s t => QuadraticH3Completion4.smoothPolarizationH3 g q hm hq ρ a b ha hb s t)
    (QuadraticAmbientSelection4.polarizationH3_spec (C := C) g q hm hq ρ a b ha hb).1
    (allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb imaginarySelfDual)
    (isClosed_allChartRange (F := C6) (V := (complexCore C).Fiber) I g ρ a b ha hb imaginarySelfDual isClosed_imaginarySelfDual)
    (fun s t => QuadraticSmoothRange4.polarized_mem_allChartRange C g q hm hq ρ a b ha hb s t)

/-- The selected genuine bounded polarization, valued in the inherited closed
real H3 subspace. Its choice is fixed once for the supplied geometry. -/
def polarizationH3Closed :=
  (exists_unique_closedPolarizationH3 g q hm hq ρ a b ha hb).choose_spec.2.choose

/-- Exact smooth agreement, inherited operator bound, and completed symmetry
of the selected map. The fully printed type is audited with the definition. -/
abbrev polarizationH3Closed_spec :=
  (exists_unique_closedPolarizationH3 g q hm hq ρ a b ha hb).choose_spec.2.choose_spec.1

/-- The original quadratic normalization on the genuine completed carriers. -/
def quadraticH3 := fun u => polarizationH3Closed g q hm hq ρ a b ha hb u u

end IndexTheory.Index.Spin4.QuadraticCompletedRange4
