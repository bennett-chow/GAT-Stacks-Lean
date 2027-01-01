import Continuation.KirbySiebenmannFiniteRetarget.Induction

/-! Every compact overlap of a genuine full-fiber diagonal bundle atlas can be retargeted. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

/-- An open neighborhood in the actual M × M carrying full-model product charts over an
open base. The charts agree on their entire fibers since each fills the same ambient set. -/
def IsDiagonalBundleNeighborhoodOn {M : Type*} [TopologicalSpace M]
    (N : Opens (M × M)) (B : Opens M) : Prop :=
  (∀ z ∈ N, z.1 ∈ B) ∧ ∀ y ∈ B,
    ∃ c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)),
      y ∈ c.baseSet ∧ c.baseSet ≤ B ∧ c.FillsOverBase N

/-- A base-preserving section-fixing actual neighborhood isomorphism transports a full-fiber
bundle atlas over the same original open base. -/
theorem IsDiagonalBundleNeighborhoodOn.transport {M : Type*} [TopologicalSpace M]
    {N N' : Opens (M × M)} {B : Opens M} (h : IsDiagonalBundleNeighborhoodOn N B)
    (H : N ≃ₜ N') (hp : ∀ z, (H z).val.1 = z.val.1)
    (hs : ∀ y (hy : (y, y) ∈ N), (H ⟨(y, y), hy⟩).val = (y, y)) :
    IsDiagonalBundleNeighborhoodOn N' B := by
  constructor
  · intro z hz
    let w := H.symm ⟨z, hz⟩
    have he : (H w).val = z := congrArg Subtype.val (H.apply_symm_apply _)
    have hb : w.val.1 = z.1 := (hp w).symm.trans (congrArg Prod.fst he)
    exact hb ▸ h.1 w.val w.property
  · intro y hy
    obtain ⟨a, ha, hB, hN⟩ := h.2 y hy
    obtain ⟨a', he, hf, _⟩ := exists_transport_full_neighborhood_chart
      (topologicalDiagonalSection (M := M)) topologicalDiagonalProjection N N' H hp hs a hN
    exact ⟨a', he.symm ▸ ha, he.le.trans hB, hf⟩

/-- Starting with a full original diagonal bundle atlas over B, achieve agreement with a
specified target chart around every point of an arbitrary compact subset of their
overlap, using no fixed finite chart cover as an input. -/
theorem exists_retarget_diagonal_compact_overlap {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M] (N : Opens (M × M)) (B : Opens M)
    (hN : IsDiagonalBundleNeighborhoodOn N B)
    (d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (K : Set M) (hK : IsCompact K)
    (hKB : K ⊆ B) (hKd : K ⊆ d.baseSet) :
    ∃ N' : Opens (M × M), IsDiagonalBundleNeighborhoodOn N' B ∧ ∃ H : N ≃ₜ N',
      (∀ z, (H z).val.1 = z.val.1) ∧
      (∀ y (hy : (y, y) ∈ N), (H ⟨(y, y), hy⟩).val = (y, y)) ∧
      ∃ V : Opens M, K ⊆ V ∧ ∀ y ∈ V, ∀ x : M, (y, x) ∈ N' ↔ (y, x) ∈ d.chart.source := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  choose a ha _ hfill using fun y : K => hN.2 y.val (hKB y.property)
  have hsmall (y : K) : ∃ C : Set M, IsCompact C ∧ y.val ∈ interior C ∧
      C ⊆ ((a y).baseSet : Set M) ∩ (d.baseSet : Set M) := by
    obtain ⟨C, hC, _, hmem, hsub⟩ := exists_compact_closed_between
      (isCompact_singleton (x := y.val)) ((a y).baseSet.isOpen.inter d.baseSet.isOpen)
      (singleton_subset_iff.mpr ⟨ha y, hKd y.property⟩)
    exact ⟨C, hC, hmem (mem_singleton _), hsub⟩
  choose C hC hmem hsub using hsmall
  have hcov : K ⊆ ⋃ y : K, interior (C y) :=
    fun y hy => mem_iUnion_of_mem (⟨y, hy⟩ : K) (hmem ⟨y, hy⟩)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y : K => interior (C y))
    (fun _ => isOpen_interior) hcov
  obtain ⟨N', H, hp, hs, V, hV, hnew⟩ := exists_retarget_diagonal_finite N d a hfill C hC
    (fun y _ hx => (hsub y hx).1) (fun y _ hx => (hsub y hx).2) t
  refine ⟨N', hN.transport H hp hs, H, hp, hs, V, ?_, hnew⟩
  intro y hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hy)
  obtain ⟨hjt, hloc⟩ := mem_iUnion.mp hj
  exact hV (mem_iUnion_of_mem j (mem_iUnion_of_mem hjt (interior_subset hloc)))

end Smoothability
