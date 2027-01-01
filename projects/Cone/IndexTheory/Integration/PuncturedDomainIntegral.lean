import IndexTheory.Integration.SmoothDomainMeasure

/-! # Additivity after removing finitely many smooth interior domains -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n+1))) H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {K : Set M}

/-- A smooth domain and its interior have the same top-form integral. The
boundary-null statement is derived from its actual smooth boundary atlas. -/
theorem integralTopFormOn_interior
    (C : SmoothBoundaryAtlas I (n+1) K) (hK : IsClosed K)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (α : DifferentialForm I M (n+1)) :
    IndexTheory.integralTopFormOn g o α (interior K) =
      IndexTheory.integralTopFormOn g o α K := by
  apply setIntegral_congr_set
  have hn := measure_eq_zero_iff_ae_notMem.mp (C.volume_frontier_eq_zero hK g)
  filter_upwards [hn] with x hx
  apply propext
  exact ⟨fun h => interior_subset h,
    fun h => (mem_interior_iff_notMem_frontier h).mpr hx⟩

end DifferentialGeometry.Topology.SmoothBoundaryAtlas

namespace IndexTheory
variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n+1))) H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Removing finitely many pairwise disjoint compact smooth domains subtracts
exactly their top-form integrals. Smoothness and compactness supply every
integrability and boundary-null fact used in the decomposition. -/
theorem integralTopFormOn_punctured_domains
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n+1))
    (α : DifferentialForm I M (n+1)) {K : Set M} (hK : IsCompact K)
    {ι : Type*} (t : Finset ι) (L : ι → Set M)
    (C : ∀ i, Topology.SmoothBoundaryAtlas I (n+1) (L i))
    (hL : ∀ i ∈ t, IsCompact (L i)) (hLK : ∀ i ∈ t, L i ⊆ K)
    (hdisj : (↑t : Set ι).PairwiseDisjoint L) :
    integralTopFormOn g o α K =
      integralTopFormOn g o α (K \ ⋃ i ∈ t, interior (L i)) +
        ∑ i ∈ t, integralTopFormOn g o α (L i) := by
  classical
  have hint := integrableOn_topFormDensity_of_isCompact g o α hK
  have hsub : (⋃ i ∈ t, interior (L i)) ⊆ K := by
    exact iUnion₂_subset fun i hi => interior_subset.trans (hLK i hi)
  have hd : (↑t : Set ι).PairwiseDisjoint (fun i => interior (L i)) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono interior_subset interior_subset
  have hi := setIntegral_sdiff
    ((isOpen_iUnion fun i => isOpen_iUnion fun (_ : i ∈ t) =>
      isOpen_interior).measurableSet)
    hint hsub
  change integralTopFormOn g o α (K \ ⋃ i ∈ t, interior (L i)) =
    integralTopFormOn g o α K - integralTopFormOn g o α (⋃ i ∈ t, interior (L i)) at hi
  rw [integralTopFormOn_biUnion_finset g o t α (fun i => interior (L i))
    (fun _ _ => isOpen_interior.measurableSet) hd
    (fun i hi => hint.mono_set (interior_subset.trans (hLK i hi)))] at hi
  have he : (∑ i ∈ t, integralTopFormOn g o α (interior (L i))) =
      ∑ i ∈ t, integralTopFormOn g o α (L i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (C i).integralTopFormOn_interior (hL i hi).isClosed g o α
  rw [he] at hi
  linarith

end IndexTheory
