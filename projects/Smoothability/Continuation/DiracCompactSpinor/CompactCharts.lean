import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact

/-! Compactness from compact bounds in local fiber charts over a compact base. -/

open Bundle Set Filter
open scoped Topology

variable {B F X : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace X]
  [CompactSpace B] [T2Space B] {p : X → B}

/-- A closed subset over a compact Hausdorff base is compact if, in a covering family
of local fiber charts, its fiber coordinates lie in compact sets. The compact coordinate
bound may depend on the chart, but is uniform over its whole base domain. -/
theorem IsClosed.isCompact_of_trivialization_compact_bounds
    {S : Set X} (hS : IsClosed S) (e : B → Trivialization F p)
    (he : ∀ a, a ∈ (e a).baseSet) (K : B → Set F) (hK : ∀ a, IsCompact (K a))
    (hbound : ∀ a z, z ∈ S → p z ∈ (e a).baseSet → ((e a) z).2 ∈ K a) :
    IsCompact S := by
  classical
  have hlocal (a : B) : ∃ L ∈ 𝓝 a, IsClosed L ∧ L ⊆ (e a).baseSet :=
    exists_mem_nhds_isClosed_subset ((e a).open_baseSet.mem_nhds (he a))
  choose L hLn hLc hLe using hlocal
  obtain ⟨T, _, hT⟩ := isCompact_univ.elim_nhds_subcover L (fun a _ => hLn a)
  let C : B → Set X := fun a => (e a).toOpenPartialHomeomorph.symm '' (L a ×ˢ K a)
  have hC (a : B) : IsCompact (C a) :=
    ((hLc a).isCompact.prod (hK a)).image_of_continuousOn
      ((e a).toOpenPartialHomeomorph.continuousOn_symm.mono
        (fun z hz => (e a).mem_target.mpr (hLe a hz.1)))
  apply (T.isCompact_biUnion (fun a _ => hC a)).of_isClosed_subset hS
  intro z hz
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (hT (mem_univ (p z)))
  refine mem_iUnion₂.mpr ⟨a, ha, ?_⟩
  have hbase : p z ∈ (e a).baseSet := hLe a hza
  refine ⟨(e a) z, ⟨?_, hbound a z hz hbase⟩, ?_⟩
  · simpa only [(e a).coe_fst' hbase] using hza
  · exact (e a).toOpenPartialHomeomorph.left_inv ((e a).mem_source.mpr hbase)
