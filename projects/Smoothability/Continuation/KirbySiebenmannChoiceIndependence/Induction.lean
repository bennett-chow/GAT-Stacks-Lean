import Continuation.KirbySiebenmannChoiceIndependence.Step

/-! Finite retargeting toward a second fixed whole-fiber neighborhood. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson

/-- Patch by patch, retain actual membership in the given target neighborhood on the
previously covered compact union. Both systems of original chart bases are fixed
before the construction. -/
theorem exists_retarget_to_diagonal_neighborhood_finite {M ι : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M] (N T : Opens (M × M))
    (d : ι → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (hd : ∀ i, (d i).FillsOverBase T)
    (a : ι → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (ha : ∀ i, (a i).FillsOverBase N)
    (K : ι → Set M) (hK : ∀ i, IsCompact (K i)) (hKa : ∀ i, K i ⊆ (a i).baseSet)
    (hKd : ∀ i, K i ⊆ (d i).baseSet) (t : Finset ι) :
    ∃ N' : Opens (M × M), ∃ H : N ≃ₜ N', (∀ z, (H z).val.1 = z.val.1) ∧
      (∀ y (hy : (y, y) ∈ N), (H ⟨(y, y), hy⟩).val = (y, y)) ∧
      ∃ V : Opens M, (⋃ i ∈ t, K i) ⊆ V ∧ ∀ y ∈ V, ∀ x : M,
        (y, x) ∈ N' ↔ (y, x) ∈ T := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨N, Homeomorph.refl N, fun _ => rfl, fun _ _ => rfl, ⊥, by simp, fun _ h => h.elim⟩
  | @insert i t _ ih =>
    obtain ⟨N₁, H₁, hπ₁, hs₁, O, hJO, hprev⟩ := ih
    obtain ⟨c, hcb, hc, _⟩ := exists_transport_full_neighborhood_chart
      (topologicalDiagonalSection (M := M)) topologicalDiagonalProjection N N₁ H₁ hπ₁ hs₁ (a i)
      (ha i)
    let U := c.baseSet ⊓ (d i).baseSet
    have hKU : K i ⊆ U := fun x hx => ⟨hcb.symm ▸ hKa i hx, hKd i hx⟩
    obtain ⟨N₂, H₂, hπ₂, hs₂, V, hV, hnew⟩ := exists_retarget_toward_diagonal_neighborhood
      N₁ T c (d i) hc (hd i) U inf_le_left inf_le_right (K i) (hK i) hKU (⋃ j ∈ t, K j)
      (t.isCompact_biUnion fun j _ => hK j) O hJO hprev
    refine ⟨N₂, H₁.trans H₂, fun z => (hπ₂ (H₁ z)).trans (hπ₁ z), ?_, V, ?_, hnew⟩
    · intro y hy
      have he := hs₁ y hy
      have hy' : (y, y) ∈ N₁ := he ▸ (H₁ ⟨(y, y), hy⟩).property
      have hp : H₁ ⟨(y, y), hy⟩ = ⟨(y, y), hy'⟩ := Subtype.ext he
      exact (congrArg (fun z : N₁ => (H₂ z).val) hp).trans (hs₂ y hy')
    · intro y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      obtain ⟨hjt, hyj⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hjt with rfl | h
      · exact hV (Or.inl hyj)
      · exact hV (Or.inr (mem_iUnion_of_mem j (mem_iUnion_of_mem h hyj)))

end Smoothability
