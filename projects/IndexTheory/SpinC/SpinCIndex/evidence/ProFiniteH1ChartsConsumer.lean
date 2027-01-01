import IndexTheory.Index.SpinCBundleCore4
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Bundle Set
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProFiniteH1ChartsConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

/-- A finite smooth partition subordinate simultaneously to the original
manifold charts and the original cocycle charts exists, including on an
empty or disconnected compact manifold. -/
theorem exists_finite_H1_chart_partition :
    ∃ s : Finset M, ∃ ρ : SmoothPartitionOfUnity s I M Set.univ,
      (∀ k : s, tsupport (ρ k) ⊆ (chartAt H (k : M)).source) ∧
      (∀ k : s, tsupport (ρ k) ⊆ C.baseSet (C.indexAt (k : M))) := by
  classical
  let U : M → Set M := fun x => (chartAt H x).source ∩ C.baseSet (C.indexAt x)
  have hU : ∀ x, IsOpen (U x) := fun x =>
    (chartAt H x).open_source.inter (C.isOpen_baseSet (C.indexAt x))
  have hcover : Set.univ ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion_of_mem x ⟨mem_chart_source H x, C.mem_baseSet_at x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  have hfinite : Set.univ ⊆ ⋃ k : s, U k := by
    simpa only [iUnion_subtype] using hs
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun k : s => U k) (fun k => hU k) hfinite
  refine ⟨s, ρ, ?_, ?_⟩
  · intro k
    exact (hρ k).trans inter_subset_left
  · intro k
    exact (hρ k).trans inter_subset_right

#check @exists_finite_H1_chart_partition
#print axioms exists_finite_H1_chart_partition
end IndexTheory.SpinCIndex.ProFiniteH1ChartsConsumer
