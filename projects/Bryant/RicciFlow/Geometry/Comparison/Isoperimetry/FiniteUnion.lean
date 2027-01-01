/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Isoperimetry.Local
import RicciFlow.Analysis.Inequalities.IsoperimetricSum
import RicciFlow.Topology.Connected.CompactComponents

/-! # Actual isoperimetry for finite unions with disjoint closures -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff ENNReal BigOperators
namespace RicciFlow.Geometry.Comparison.Isoperimetry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same constant works on a finite open union with pairwise disjoint
closures. Both area and volume are the actual metric measures, possibly infinite. -/
theorem isoperimetric_biUnion_finset {ι : Type*} (s : Finset ι) (Ω : ι → Set M)
    (g : SmoothRiemannianMetric I M) (k : ℝ≥0∞) (hn : 2 ≤ Module.finrank ℝ E)
    (ho : ∀ i ∈ s, IsOpen (Ω i))
    (hd : (s : Set ι).PairwiseDisjoint (fun i => closure (Ω i)))
    (h : ∀ i ∈ s, k * (Integral.Measure.riemannianVolumeMeasure I M g (Ω i)) ^
      (Module.finrank ℝ E - 1) ≤ boundaryArea g (Ω i) ^ Module.finrank ℝ E) :
    k * (Integral.Measure.riemannianVolumeMeasure I M g (⋃ i ∈ s, Ω i)) ^
      (Module.finrank ℝ E - 1) ≤ boundaryArea g (⋃ i ∈ s, Ω i) ^ Module.finrank ℝ E := by
  have hdΩ : (s : Set ι).PairwiseDisjoint Ω :=
    fun i hi j hj hij => (hd hi hj hij).mono subset_closure subset_closure
  have hdF : (s : Set ι).PairwiseDisjoint (fun i => frontier (Ω i)) :=
    fun i hi j hj hij => (hd hi hj hij).mono frontier_subset_closure frontier_subset_closure
  have hvol := measure_biUnion_finset
    (μ := Integral.Measure.riemannianVolumeMeasure I M g) hdΩ
    (fun i hi => (ho i hi).measurableSet)
  have harea : boundaryArea g (⋃ i ∈ s, Ω i) = ∑ i ∈ s, boundaryArea g (Ω i) := by
    unfold boundaryArea
    rw [RicciFlow.Topology.frontier_biUnion_eq_of_pairwise_disjoint_closure s Ω ho hd]
    exact measure_biUnion_finset hdF (fun _ _ => isClosed_frontier.measurableSet)
  rw [hvol, harea]
  exact RicciFlow.Analysis.Inequalities.isoperimetric_inequality_sum s
    (fun i => boundaryArea g (Ω i))
    (fun i => Integral.Measure.riemannianVolumeMeasure I M g (Ω i))
    k hn h

/-- Specialization to the exact source deficit and Euclidean constant. -/
theorem IsoperimetricInequality.biUnion_finset {ι : Type*} (s : Finset ι) (Ω : ι → Set M)
    {g : SmoothRiemannianMetric I M} {δ : ℝ} (hn : 2 ≤ Module.finrank ℝ E)
    (ho : ∀ i ∈ s, IsOpen (Ω i))
    (hd : (s : Set ι).PairwiseDisjoint (fun i => closure (Ω i)))
    (h : ∀ i ∈ s, IsoperimetricInequality g δ (Ω i)) :
    IsoperimetricInequality g δ (⋃ i ∈ s, Ω i) :=
  isoperimetric_biUnion_finset s Ω g
    (ENNReal.ofReal (1 - δ) * euclideanConstant (Module.finrank ℝ E)) hn ho hd h

end RicciFlow.Geometry.Comparison.Isoperimetry
