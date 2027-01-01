import Continuation.KirbySiebenmannHomeomorphismNaturality.All

/-! The same total-space map carries every literal source fiber to the requested target fiber. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson

example {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    (e : M ≃ₜ P) (N : Opens (M × M)) (T : Opens (P × P))
    (hN : IsDiagonalBundleNeighborhoodOn N ⊤) (hT : IsDiagonalBundleNeighborhoodOn T ⊤) :
    ∃ H : N ≃ₜ T, (∀ x : M, H '' {z : N | z.val.1 = x} = {w : T | w.val.1 = e x}) ∧
      ∀ x (hx : (x, x) ∈ N) (hxe : (e x, e x) ∈ T), H ⟨(x, x), hx⟩ = ⟨(e x, e x), hxe⟩ := by
  obtain ⟨H, hp, hi, hs⟩ := exists_diagonal_neighborhood_isomorphism_over_homeomorph e N T hN hT
  refine ⟨H, fun x => ?_, hs⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hp w).trans (congrArg e hw)
  · intro hz
    have hx : z.val.1 = e x := hz
    exact ⟨H.symm z, (hi z).trans ((congrArg e.symm hx).trans (e.symm_apply_apply x)),
      H.apply_symm_apply z⟩
