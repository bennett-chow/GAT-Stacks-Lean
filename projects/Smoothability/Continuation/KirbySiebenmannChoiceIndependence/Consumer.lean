import Continuation.KirbySiebenmannChoiceIndependence.All

/-! One base-preserving isomorphism transports the actual fibers and their diagonal points. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson

example {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    (N T : Opens (M × M)) (hN : IsDiagonalBundleNeighborhoodOn N ⊤)
    (hT : IsDiagonalBundleNeighborhoodOn T ⊤) :
    ∃ H : N ≃ₜ T, (∀ x : M, H '' {z : N | z.val.1 = x} = {z : T | z.val.1 = x}) ∧
      ∀ x (hx : (x, x) ∈ N) (hx' : (x, x) ∈ T), H ⟨(x, x), hx⟩ = ⟨(x, x), hx'⟩ := by
  obtain ⟨H, hp, hi, hs⟩ := exists_diagonal_bundle_neighborhood_isomorphism N T hN hT
  refine ⟨H, fun x => ?_, hs⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hp w).trans hw
  · intro hz
    exact ⟨H.symm z, (hi z).trans hz, H.apply_symm_apply z⟩
