import Continuation.KirbySiebenmannFiniteRetarget.Compact

/-! Restriction and open gluing of actual diagonal neighborhoods with full-fiber charts. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson
variable {M : Type*} [TopologicalSpace M]

/-- The actual total-space restriction by the first projection. -/
def restrictDiagonalNeighborhood (N : Opens (M × M)) (B : Opens M) : Opens (M × M) :=
  ⟨(N : Set (M × M)) ∩ Prod.fst ⁻¹' (B : Set M), N.isOpen.inter (B.isOpen.preimage continuous_fst)⟩

theorem IsDiagonalBundleNeighborhoodOn.empty : IsDiagonalBundleNeighborhoodOn
    (⊥ : Opens (M × M)) (⊥ : Opens M) := ⟨fun _ hz => hz.elim, fun _ hy => hy.elim⟩

theorem TopologicalMicrobundleChart.isDiagonalBundleNeighborhoodOn
    (c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) :
    IsDiagonalBundleNeighborhoodOn c.totalSet c.baseSet := by
  refine ⟨fun _ hz => c.projection_mem_base_of_source hz, fun y hy => ⟨c, hy, le_rfl, ?_⟩⟩
  change c.chart.source = c.chart.source ∩ Prod.fst ⁻¹' (c.baseSet : Set M)
  exact (inter_eq_left.mpr fun z hz => c.projection_mem_base_of_source hz).symm

theorem IsDiagonalBundleNeighborhoodOn.restrict {N : Opens (M × M)} {B : Opens M}
    (h : IsDiagonalBundleNeighborhoodOn N B) (U : Opens M) (hU : U ≤ B) :
    IsDiagonalBundleNeighborhoodOn (restrictDiagonalNeighborhood N U) U := by
  refine ⟨fun _ hz => hz.2, fun y hy => ?_⟩
  obtain ⟨a, ha, _, hf⟩ := h.2 y (hU hy)
  let A := a.baseSet ⊓ U
  refine ⟨a.restrictBase A inf_le_left, ⟨ha, hy⟩, inf_le_right, ?_⟩
  change (a.restrictBase A inf_le_left).chart.source =
    ((N : Set (M × M)) ∩ Prod.fst ⁻¹' (U : Set M)) ∩ Prod.fst ⁻¹' (A : Set M)
  rw [a.restrictBase_source, show a.chart.source =
    (N : Set (M × M)) ∩ Prod.fst ⁻¹' (a.baseSet : Set M) from hf]
  ext z
  constructor
  · rintro ⟨⟨hz, _⟩, hb⟩
    exact ⟨⟨hz, hb.2⟩, hb⟩
  · rintro ⟨⟨hz, _⟩, hb⟩
    exact ⟨⟨hz, hb.1⟩, hb⟩

private theorem fills_union {N T : Opens (M × M)} {A B : Opens M}
    (hT : IsDiagonalBundleNeighborhoodOn T B)
    (ha : ∀ y ∈ A, y ∈ B → ∀ x : M, (y, x) ∈ N ↔ (y, x) ∈ T)
    (c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (hc : c.baseSet ≤ A) (hN : c.FillsOverBase N) :
    c.FillsOverBase (N ⊔ T) := by
  change c.chart.source = ((N : Set (M × M)) ∪ T) ∩ Prod.fst ⁻¹' (c.baseSet : Set M)
  rw [show c.chart.source = (N : Set (M × M)) ∩ Prod.fst ⁻¹' (c.baseSet : Set M) from hN]
  ext z
  constructor
  · rintro ⟨hz, hb⟩
    exact ⟨Or.inl hz, hb⟩
  · rintro ⟨hz, hb⟩
    refine ⟨hz.elim id (fun ht => ?_), hb⟩
    exact (ha z.1 (hc hb) (hT.1 z ht) z.2).mpr ht

/-- Agreement of the original whole fibers on the base overlap gives full charts for the
union of the original open total sets. -/
theorem IsDiagonalBundleNeighborhoodOn.union {N T : Opens (M × M)} {A B : Opens M}
    (hN : IsDiagonalBundleNeighborhoodOn N A) (hT : IsDiagonalBundleNeighborhoodOn T B)
    (ha : ∀ y ∈ A, y ∈ B → ∀ x : M, (y, x) ∈ N ↔ (y, x) ∈ T) :
    IsDiagonalBundleNeighborhoodOn (N ⊔ T) (A ⊔ B) := by
  constructor
  · intro z hz
    exact (show z ∈ N ∨ z ∈ T from hz).elim (fun h => Or.inl (hN.1 z h))
      (fun h => Or.inr (hT.1 z h))
  · intro y hy
    rcases (show y ∈ A ∨ y ∈ B from hy) with h | h
    · obtain ⟨c, hc, hcA, hfill⟩ := hN.2 y h
      exact ⟨c, hc, hcA.trans le_sup_left, fills_union hT ha c hcA hfill⟩
    · obtain ⟨c, hc, hcB, hfill⟩ := hT.2 y h
      refine ⟨c, hc, hcB.trans le_sup_right, ?_⟩
      simpa only [sup_comm T N] using
        fills_union hN (fun y hb ha' x => (ha y ha' hb x).symm) c hcB hfill

end Smoothability
