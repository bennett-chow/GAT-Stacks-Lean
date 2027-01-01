import Continuation.KirbySiebenmannChoiceIndependence.Induction

/-! Choice independence of full-fiber neighborhoods of the original diagonal. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

/-- The full-chart condition used in the global diagonal theorem is exactly the atlas
condition over the entire original base. -/
theorem isDiagonalBundleNeighborhoodOn_top_iff {M : Type*} [TopologicalSpace M]
    (N : Opens (M × M)) : IsDiagonalBundleNeighborhoodOn N ⊤ ↔
      ∀ y : M, ∃ c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)), y ∈ c.baseSet ∧
          c.chart.source = (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) := by
  constructor
  · intro h y
    obtain ⟨c, hy, _, hc⟩ := h.2 y trivial
    exact ⟨c, hy, hc⟩
  · intro h
    refine ⟨fun _ _ => trivial, fun y _ => ?_⟩
    obtain ⟨c, hy, hc⟩ := h y
    exact ⟨c, hy, le_top, hc⟩

/-- Any two whole-fiber bundle neighborhoods of the fixed original diagonal are
isomorphic over the original manifold. Both directions preserve the original first
projection, and the homeomorphism carries every original diagonal point to itself. -/
theorem exists_diagonal_bundle_neighborhood_isomorphism {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] (N T : Opens (M × M))
    (hN : IsDiagonalBundleNeighborhoodOn N ⊤) (hT : IsDiagonalBundleNeighborhoodOn T ⊤) :
    ∃ H : N ≃ₜ T, (∀ z, (H z).val.1 = z.val.1) ∧
      (∀ z, (H.symm z).val.1 = z.val.1) ∧
      ∀ y (hy : (y, y) ∈ N) (hy' : (y, y) ∈ T), H ⟨(y, y), hy⟩ = ⟨(y, y), hy'⟩ := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  choose a ha hfillA using (isDiagonalBundleNeighborhoodOn_top_iff N).mp hN
  choose d hd hfillD using (isDiagonalBundleNeighborhoodOn_top_iff T).mp hT
  have hsmall (x : M) : ∃ C : Set M, IsCompact C ∧ x ∈ interior C ∧
      C ⊆ ((a x).baseSet : Set M) ∩ (d x).baseSet := by
    obtain ⟨C, hC, _, hm, hsub⟩ := exists_compact_closed_between (isCompact_singleton (x := x))
      ((a x).baseSet.isOpen.inter (d x).baseSet.isOpen) (singleton_subset_iff.mpr ⟨ha x, hd x⟩)
    exact ⟨C, hC, hm (mem_singleton x), hsub⟩
  choose C hC hmem hsub using hsmall
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (univ : Set M)).elim_finite_subcover
    (fun x : M => interior (C x)) (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion_of_mem y (hmem y))
  obtain ⟨N', H, hproj, hsec, V, hV, hagree⟩ := exists_retarget_to_diagonal_neighborhood_finite
    N T d hfillD a hfillA C hC (fun x _ hp => (hsub x hp).1) (fun x _ hp => (hsub x hp).2) t
  have hall (y : M) : y ∈ V := by
    obtain ⟨i, h⟩ := mem_iUnion.mp (ht (mem_univ y))
    obtain ⟨hi, hy⟩ := mem_iUnion.mp h
    exact hV (mem_iUnion_of_mem i (mem_iUnion_of_mem hi (interior_subset hy)))
  have heq : (N' : Set (M × M)) = T := by
    ext z
    exact hagree z.1 (hall z.1) z.2
  let G := H.trans (Homeomorph.setCongr heq)
  have hG (z : N) : (G z).val.1 = z.val.1 := hproj z
  refine ⟨G, hG, ?_, fun y hy _ => Subtype.ext (hsec y hy)⟩
  intro w
  have h := (hG (G.symm w)).symm
  rwa [G.apply_symm_apply] at h

end Smoothability
