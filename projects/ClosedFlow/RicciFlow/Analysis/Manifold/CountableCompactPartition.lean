/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.CompactPartition
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Countable smooth partitions with compact chart supports

Prescribe a neighborhood at each point and construct a countable partition
whose individual supports are compact and lie in one prescribed chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff

namespace SmoothPartitionOfUnity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A countable smooth partition with compact supports in prescribed chart neighborhoods. -/
theorem exists_countable_compactSupport_subordinate_chartAt
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ S : Set M, S.Countable ∧ ∃ ρ : SmoothPartitionOfUnity S I M univ,
      ∀ i : S, HasCompactSupport (ρ i) ∧
        tsupport (ρ i) ⊆ U i ∩ (chartAt H (i : M)).source := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hneigh (x : M) : ∃ K : Set M, IsCompact K ∧ x ∈ interior K ∧
      K ⊆ U x ∩ (chartAt H x).source := by
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset
      (isOpen_interior.inter (chartAt H x).open_source)
      ⟨mem_interior_iff_mem_nhds.mpr (hU x), mem_chart_source H x⟩
    exact ⟨K, hK, hxK, fun y hy => ⟨interior_subset (hKU hy).1, (hKU hy).2⟩⟩
  choose K hK hxK hKU using hneigh
  obtain ⟨S, hSc, hS⟩ := countable_cover_nhds_of_sigmaCompact
    (fun x => isOpen_interior.mem_nhds (hxK x))
  have hcover : univ ⊆ ⋃ i : S, interior (K i) := by
    intro x _
    have hx : x ∈ ⋃ y ∈ S, interior (K y) := by rw [hS]; trivial
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩
  obtain ⟨ρ, hρ⟩ := exists_isSubordinate I isClosed_univ
    (fun i : S => interior (K i)) (fun _ => isOpen_interior) hcover
  refine ⟨S, hSc, ρ, fun i => ?_⟩
  have hs : tsupport (ρ i) ⊆ K i := (hρ i).trans interior_subset
  exact ⟨(hK i).of_isClosed_subset (isClosed_tsupport _) hs, hs.trans (hKU i)⟩

end SmoothPartitionOfUnity
