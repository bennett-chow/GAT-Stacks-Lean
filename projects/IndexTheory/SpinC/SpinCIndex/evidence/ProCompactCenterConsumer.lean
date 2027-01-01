import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sets.Opens

/-! Shrink a genuine local center family to compact center sets and extract
a finite cover. No global center, nonemptiness or connectedness is assumed.
The neighborhood at each center is retained, so all its geometric data remain
valid on the corresponding compact center set. -/

open Set
namespace IndexTheory.SpinCIndex.ProCompactCenterConsumer

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]

/-- Every chosen open center neighborhood has a smaller open neighborhood
with compact closure, and finitely many of those smaller neighborhoods cover.
The empty manifold is allowed without selecting a distinguished center. -/
theorem exists_finite_compact_center_cover
    (S : M → TopologicalSpace.Opens M) (hS : ∀ p, p ∈ S p) :
    ∃ V : M → Set M, ∃ centers : Finset M,
      (∀ p, IsOpen (V p) ∧ p ∈ V p ∧ closure (V p) ⊆ S p ∧ IsCompact (closure (V p))) ∧
      (∀ x, ∃ p ∈ centers, x ∈ V p) ∧
      (∀ x, ∃ p ∈ centers, x ∈ closure (V p)) := by
  classical
  have hv (p : M) : ∃ V : Set M,
      IsOpen V ∧ p ∈ V ∧ closure V ⊆ S p ∧ IsCompact (closure V) := by
    obtain ⟨V, hV, hpV, hVS, hVc⟩ :=
      exists_open_between_and_isCompact_closure (isCompact_singleton (x := p))
        (S p).isOpen (singleton_subset_iff.mpr (hS p))
    exact ⟨V, hV, hpV (mem_singleton p), hVS, hVc⟩
  choose V hV using hv
  obtain ⟨centers, hcover⟩ := isCompact_univ.elim_finite_subcover V (fun p => (hV p).1)
    (fun x _ => mem_iUnion.mpr ⟨x, (hV x).2.1⟩)
  have hc (x : M) : ∃ p ∈ centers, x ∈ V p := by
    simpa only [mem_iUnion, exists_prop] using hcover (mem_univ x)
  refine ⟨V, centers, hV, hc, ?_⟩
  intro x
  obtain ⟨p, hp, hx⟩ := hc x
  exact ⟨p, hp, subset_closure hx⟩

#check @exists_finite_compact_center_cover
#print axioms exists_finite_compact_center_cover

end IndexTheory.SpinCIndex.ProCompactCenterConsumer
