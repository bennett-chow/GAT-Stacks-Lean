import Continuation.KirbySiebenmannHomeomorphismNaturality.Pullback

/-! Compare independently chosen diagonal bundle neighborhoods on homeomorphic manifolds. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson
variable {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]

/-- On the literal preimage the natural diagonal total-space map is the restriction
of e × e. Both intrinsic point coordinates and the old ambient topology are retained. -/
def diagonalNeighborhoodPullbackIso (e : M ≃ₜ P) (T : Opens (P × P)) :
    homeomorphPullbackDiagonalNeighborhood e T ≃ₜ T :=
  (e.prodCongr e).subtype fun _ => Iff.rfl

theorem diagonalNeighborhoodPullbackIso_apply (e : M ≃ₜ P) (T : Opens (P × P))
    (z : homeomorphPullbackDiagonalNeighborhood e T) :
    (diagonalNeighborhoodPullbackIso e T z).val = (e z.val.1, e z.val.2) := rfl

/-- Independently chosen whole-fiber representatives on the two original manifolds compare
by a homeomorphism over e, with inverse over e⁻¹ and all actual diagonal points sent to
the corresponding diagonal points. -/
theorem exists_diagonal_neighborhood_isomorphism_over_homeomorph
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    (e : M ≃ₜ P) (N : Opens (M × M)) (T : Opens (P × P))
    (hN : IsDiagonalBundleNeighborhoodOn N ⊤) (hT : IsDiagonalBundleNeighborhoodOn T ⊤) :
    ∃ H : N ≃ₜ T, (∀ z, (H z).val.1 = e z.val.1) ∧
      (∀ z, (H.symm z).val.1 = e.symm z.val.1) ∧
      ∀ x (hx : (x, x) ∈ N) (hxe : (e x, e x) ∈ T), H ⟨(x, x), hx⟩ = ⟨(e x, e x), hxe⟩ := by
  let T' := homeomorphPullbackDiagonalNeighborhood e T
  let J := diagonalNeighborhoodPullbackIso e T
  obtain ⟨G, hp, hi, hs⟩ := exists_diagonal_bundle_neighborhood_isomorphism N T' hN
    (isDiagonalBundleNeighborhoodOn_pullback_top e T hT)
  refine ⟨G.trans J, fun z => congrArg e (hp z), fun z => hi (J.symm z), ?_⟩
  intro x hx hxe
  have hz : (x, x) ∈ T' := hxe
  exact (congrArg J (hs x hx hz)).trans (Subtype.ext rfl)

end Smoothability
