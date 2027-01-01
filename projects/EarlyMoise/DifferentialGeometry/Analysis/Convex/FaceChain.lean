import DifferentialGeometry.Analysis.Convex.ExtremeTopology
import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite

open Set

private theorem exists_greatest_face {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {C : Set (Set E)} (hfin : C.Finite)
    (hchain : IsChain (IsExtreme ℝ) C) (hne : C.Nonempty) :
    ∃ s ∈ C, ∀ t ∈ C, IsExtreme ℝ s t := by
  obtain ⟨s, hs⟩ := hfin.exists_maximal hne
  refine ⟨s, hs.1, fun t ht => ?_⟩
  by_cases hst : s = t
  · subst t
    exact IsExtreme.rfl
  rcases hchain hs.1 ht hst with h | h
  · exact h
  · exact (hst (hs.eq_of_subset ht h.subset)).elim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsChain.affineIndependent_of_mem_intrinsicInterior {C : Set (Set E)}
    (hchain : IsChain (IsExtreme ℝ) C) (hfin : C.Finite)
    (hconv : ∀ s ∈ C, Convex ℝ s) (c : Set E → E)
    (hc : ∀ s ∈ C, c s ∈ intrinsicInterior ℝ s) :
    AffineIndependent ℝ (fun s : C => c s) := by
  classical
  induction hn : C.ncard using Nat.strong_induction_on generalizing C with
  | h n ih =>
    obtain rfl | hne := C.eq_empty_or_nonempty
    · exact affineIndependent_of_subsingleton ℝ _
    obtain ⟨s, hs, hmax⟩ := exists_greatest_face hfin hchain hne
    obtain hrem | hrem := (C \ {s}).eq_empty_or_nonempty
    · have hsub : C ⊆ {s} := sdiff_eq_empty.mp hrem
      have : Subsingleton C := (subsingleton_of_subset_singleton hsub).coe_sort
      exact affineIndependent_of_subsingleton ℝ _
    have hsmaller : (C \ {s}).ncard < n := by
      rw [← hn]
      exact ncard_sdiff_singleton_lt_of_mem hs hfin
    have hrest := ih _ hsmaller (hchain.mono sdiff_subset) hfin.sdiff
      (fun t ht => hconv t ht.1) (fun t ht => hc t ht.1) rfl
    let i : C := ⟨s, hs⟩
    let e : {j : C // j ≠ i} ↪ ↥(C \ {s}) :=
      ⟨fun j => ⟨j.val.val, j.val.property, fun heq => j.property (Subtype.ext heq)⟩,
        fun j k hjk => Subtype.ext (Subtype.ext
          (congrArg (fun x : ↥(C \ {s}) => x.val) hjk))⟩
    have hind : AffineIndependent ℝ (fun j : {j : C // j ≠ i} => c j.val.val) :=
      hrest.comp_embedding e
    apply hind.affineIndependent_of_notMem_span
    obtain ⟨t, ht, htmax⟩ := exists_greatest_face hfin.sdiff
      (hchain.mono sdiff_subset) hrem
    intro hx
    apply (hmax t ht.1).notMem_affineSpan_of_mem_intrinsicInterior
      (hconv t ht.1) ht.2 (hc s hs)
    apply affineSpan_mono ℝ ?_ hx
    rintro x ⟨j, hj, rfl⟩
    have hjmem : j.val ∈ C \ {s} :=
      ⟨j.property, fun heq => hj (Subtype.ext heq)⟩
    exact (htmax j.val hjmem).subset (intrinsicInterior_subset (hc j.val j.property))
