import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens

/-! Choosing a cover label at each point that works on every refined chart containing it. -/
noncomputable section
open Set TopologicalSpace
namespace Smoothability
variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]

/-- Every point has a chosen original chart containing each whole refined open set
that meets that point. This allows labels to be chosen at singular simplex vertices. -/
theorem exists_vertex_cover_refinement (U : ι → Opens M) (hU : ∀ x, ∃ i, x ∈ U i) :
    ∃ a : M → ι, ∃ V : M → Opens M, (∀ x, x ∈ V x) ∧
      ∀ x p, p ∈ V x → (V x : Set M) ⊆ U (a p) := by
  classical
  choose b hb using hU
  have hsmall (x : M) : ∃ K : Set M, IsClosed K ∧ x ∈ interior K ∧ K ⊆ U (b x) := by
    obtain ⟨K, _, hclosed, hmem, hsub⟩ := exists_compact_closed_between
      (isCompact_singleton (x := x)) (U (b x)).isOpen (singleton_subset_iff.mpr (hb x))
    exact ⟨K, hclosed, hmem (mem_singleton x), hsub⟩
  choose K hclosed hmem hsub using hsmall
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (univ : Set M)).elim_finite_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion_of_mem y (hmem y))
  have hsel (p : M) : ∃ j ∈ t, p ∈ K j := by
    have hp := ht (mem_univ p)
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp
    obtain ⟨hjt, hjp⟩ := mem_iUnion.mp hj
    exact ⟨j, hjt, interior_subset hjp⟩
  choose j hjt hjp using hsel
  let cut (x i : M) : Set M := if x ∈ K i then U (b i) else (K i)ᶜ
  have hopen (x i : M) : IsOpen (cut x i) := by
    unfold cut
    split_ifs
    · exact (U _).isOpen
    · exact (hclosed i).isOpen_compl
  let V (x : M) : Opens M := ⟨⋂ i ∈ t, cut x i, isOpen_biInter_finset fun i _ => hopen x i⟩
  refine ⟨fun p => b (j p), V, ?_, ?_⟩
  · intro x
    apply mem_iInter₂.mpr
    intro i _
    by_cases hi : x ∈ K i
    · simpa only [cut, ite_eq_left hi] using hsub i hi
    · simpa only [cut, ite_eq_right hi, mem_compl_iff] using hi
  · intro x p hp y hy
    have hp' := mem_iInter₂.mp (show p ∈ ⋂ i ∈ t, cut x i from hp) (j p) (hjt p)
    have hy' := mem_iInter₂.mp (show y ∈ ⋂ i ∈ t, cut x i from hy) (j p) (hjt p)
    by_cases hx : x ∈ K (j p)
    · simpa only [cut, ite_eq_left hx] using hy'
    · have hnot : p ∉ K (j p) := by
        simpa only [cut, ite_eq_right hx, mem_compl_iff] using hp'
      exact (hnot (hjp p)).elim

end Smoothability
