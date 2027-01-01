import IndexTheory.Index.HermitianH3DefiningSup
import IndexTheory.Index.MetricCotangentH3Real
import Mathlib.Tactic.Linter
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.CotangentH3SupBound
open Bundle Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open MetricComplexCotangent MetricCotangentH3Real
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {g : SmoothRiemannianMetric I M} (Q : MetricCoframeCover g ι)
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Actual original real one-forms inherit the global bound with the literal
fixed-real H3 norm, uniformly before all coefficients. -/
theorem exists_realH3_pointwise_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M),
      ∀ x, ‖Q.fromRealForm β x‖ ≤ K * ‖realSmoothH3 Q ρ a b ha hb β‖ := by
  have hex := HermitianH3DefiningSup.exists_global_sup_le_H3
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (by simp)
  refine ⟨hex.choose,hex.choose_spec.1,?_⟩
  intro β x
  exact hex.choose_spec.2 (Q.fromRealForm β) x

/-- The actual metric covector size is controlled by the SAME original real H3
norm, with one constant chosen before all original smooth real coefficients. -/
theorem exists_covectorSizeSq_le_realH3 :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ β : Spin4.VariationWeitzenbock4.SmoothRealOneForm (I := I) (M := M),
      ∀ x, Spin4.VariationCompact4.covectorSizeSq g β x ≤
        (K * ‖realSmoothH3 Q ρ a b ha hb β‖)^2 := by
  have hex := exists_realH3_pointwise_bound Q ρ a b ha hb
  refine ⟨hex.choose,hex.choose_spec.1,?_⟩
  intro β x
  exact (Q.fromRealForm_norm_sq β x).symm.le.trans
    (pow_le_pow_left₀ (norm_nonneg _) (hex.choose_spec.2 β x) 2)
end IndexTheory.Index.CotangentH3SupBound
