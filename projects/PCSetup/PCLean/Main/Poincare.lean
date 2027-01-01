import PCLean.Topology.Basic
import PCLean.Surgery.Basic

/-!
# The Poincaré conjecture

Statement of the main theorem. Every closed, simply connected, smooth
3-manifold is diffeomorphic to `S³`.

The proof will be assembled from the Ricci-flow-with-surgery machinery in
`PCLean.Surgery` together with the topological argument that a manifold
obtained by gluing finitely many spherical space forms and `S² × S¹`
pieces, which is simply connected, is `S³`.
-/

namespace PCLean

/-- **Poincaré conjecture** (Perelman 2002–2003, after Hamilton).

TODO: upgrade the conclusion from homeomorphism to diffeomorphism
(`Diffeomorph`) once smooth structures on `Sphere3` are set up. -/
theorem poincare_conjecture (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [ClosedManifold3 M]
    (hM : IsSimplyConnected M) : Nonempty (M ≃ₜ Sphere3) := by
  sorry

end PCLean
