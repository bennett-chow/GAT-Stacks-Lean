import IndexTheory.Index.SpinorH3SupBound4
import IndexTheory.Index.H3ContinuousChart
import IndexTheory.Index.SpinorH3ChartDerivatives4
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
namespace IndexTheory.Index.Spin4.H3ContinuousChart4
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionChartL2 HermitianSectionH3 HermitianSectionL2 WeakDirac4
open DifferentialGeometry.Integral.Measure
open scoped BoundedContinuousFunction
open scoped Manifold ContDiff Topology ENNReal
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun i : Fin (Module.finrank ℝ E4) => EuclideanSpace.single i (1 : ℝ))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
  [I.Boundaryless] [CompactSpace M]
  (a b : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
  (ha : tsupport χ ⊆ (chartAt H a).source)
  (hb : tsupport χ ⊆ C.baseSet (C.indexAt b))

variable (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
  (a₀ b₀ : J → M)
  (ha₀ : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b₀ j)))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem paired_extension {A B : Type*}
    (P Q : ℝ → Prop) (R : ℝ → A → Prop) (S : ℝ → B → Prop)
    (h : ∃ K : ℝ, 0 ≤ K ∧ P K ∧ Q K)
    (hp : ∀ K, 0 ≤ K → P K → ∃! a, R K a)
    (hn : ∀ K, 0 ≤ K → Q K → ∃! b, S K b) :
    ∃ K : ℝ, 0 ≤ K ∧ (∃! a, R K a) ∧ (∃! b, S K b) := by
  obtain ⟨K,hK,hpK,hnK⟩ := h
  exact ⟨K,hK,hp K hK hpK,hn K hK hnK⟩

include hχ ha hb q hm hq in
/-- Both original H3 chiralities have unique bounded continuous cutoff-chart
maps, with one actual geometric operator-norm bound. No smooth sup estimate
is assumed: it is supplied by the actual ordered-third spinor estimate.
These maps are exact on original smooth sections and agree AE with the
original Hermitian L2 chart maps on ordinary Euclidean volume. -/
theorem exists_actual_continuous_chiral_charts :
    ∃ K : ℝ, 0 ≤ K ∧
      (∃! T : H3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
          I g ρ a₀ b₀ ha₀ hb₀ →L[ℂ] (EuStd →ᵇ positiveSpinors),
        (∀ s x, T (smoothEmbeddingH3 (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I g ρ a₀ b₀ ha₀ hb₀ s) x =
          chartCoordinatesLinear (F := positiveSpinors) (V := C.positiveCore.Fiber)
            I a b χ (toSection (F := positiveSpinors) (V := C.positiveCore.Fiber) I _ s) x) ∧
        (∀ u, (T u : EuStd → positiveSpinors) =ᵐ[volume]
          (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g a b hχ ha hb
            (inclusion (F := positiveSpinors) (V := C.positiveCore.Fiber)
              I g ρ a₀ b₀ ha₀ hb₀ u) : EuStd → positiveSpinors)) ∧ ‖T‖ ≤ K) ∧
      (∃! T : H3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
          I g ρ a₀ b₀ ha₀ hb₀ →L[ℂ] (EuStd →ᵇ negativeSpinors),
        (∀ s x, T (smoothEmbeddingH3 (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I g ρ a₀ b₀ ha₀ hb₀ s) x =
          chartCoordinatesLinear (F := negativeSpinors) (V := C.negativeCore.Fiber)
            I a b χ (toSection (F := negativeSpinors) (V := C.negativeCore.Fiber) I _ s) x) ∧
        (∀ u, (T u : EuStd → negativeSpinors) =ᵐ[volume]
          (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g a b hχ ha hb
            (inclusion (F := negativeSpinors) (V := C.negativeCore.Fiber)
              I g ρ a₀ b₀ ha₀ hb₀ u) : EuStd → negativeSpinors)) ∧ ‖T‖ ≤ K) := by
  exact paired_extension _ _ _ _
    (H3SupBound4.exists_actual_cutoff_sup_le_H3 C a b hχ ha hb g q hm hq
      ρ a₀ b₀ ha₀ hb₀)
    (fun K hK hbound => H3ContinuousChart.exists_unique_continuous_chart_of_sup_bound
      (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g ρ a₀ b₀ ha₀ hb₀ a b hχ ha hb hK hbound)
    (fun K hK hbound => H3ContinuousChart.exists_unique_continuous_chart_of_sup_bound
      (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g ρ a₀ b₀ ha₀ hb₀ a b hχ ha hb hK hbound)

end IndexTheory.Index.Spin4.H3ContinuousChart4
