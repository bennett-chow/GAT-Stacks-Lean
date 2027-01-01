import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.FiberBundle.Basic

/-!
# Finite actual chart partitions from compactness

The finite smooth partition is constructed from compactness and the actual
neighborhood cover. Its closed supports are contained in the actual base
charts and the supplied neighborhood sets, in particular the actual bundle
trivialization domains. No finite covering/partition existence is assumed.

The cocycle-domain consumer supplies one partition for both actual chiral
bundles, whose atlas base sets are the same. This geometric construction has
no Sobolev, measure, or Dirac prerequisite.
-/

noncomputable section
namespace IndexTheory.Index.HermitianSectionChartCover
open Bundle Filter Set
open scoped Manifold ContDiff Topology
universe uE uH uM uF uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {F : Type uF} [TopologicalSpace F] {V : M → Type uV}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

omit [TopologicalSpace F] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] in
/-- A finite smooth partition is subordinate to the ACTUAL base charts and
any supplied neighborhood family. The finite covering is proved from compactness. -/
theorem exists_finite_chart_partition_of_nhds (U : M → Set M)
    (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ (J : Type uM) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I M Set.univ)
      (c : J → M),
      (∀ j, tsupport (ρ j) ⊆ (chartAt H (c j)).source) ∧
      (∀ j, tsupport (ρ j) ⊆ U (c j)) := by
  let W : M → Set M := fun x => (chartAt H x).source ∩ U x
  have hW (x : M) (_hx : x ∈ (Set.univ : Set M)) : W x ∈ 𝓝 x :=
    inter_mem ((chartAt H x).open_source.mem_nhds (mem_chart_source H x)) (hU x)
  obtain ⟨J, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate I isClosed_univ hW
  let : Fintype J := fs.fintype
  refine ⟨J, inferInstance, fs.toSmoothPartitionOfUnity, fs.c, ?_, ?_⟩
  · intro j x hx
    exact (hfs.toSmoothPartitionOfUnity j hx).1
  · intro j x hx
    exact (hfs.toSmoothPartitionOfUnity j hx).2

/-- Compactness produces an ACTUAL finite smooth partition of unity whose
closed supports lie in both the actual base chart and bundle chart at its
center. No externally supplied cover/partition existence hypothesis. -/
theorem exists_finite_chart_partition :
    ∃ (J : Type uM) (_ : Fintype J) (ρ : SmoothPartitionOfUnity J I M Set.univ)
      (c : J → M),
      (∀ j, tsupport (ρ j) ⊆ (chartAt H (c j)).source) ∧
      (∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (c j)).baseSet) :=
  exists_finite_chart_partition_of_nhds I
    (fun x => (trivializationAt F V x).baseSet)
    (fun x => (trivializationAt F V x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x))

end IndexTheory.Index.HermitianSectionChartCover
