import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Existence
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.IrreducibleOfPrime

/-! # Start the comparison with oriented smooth prime factors

The factor list records an oriented diffeomorphism of its connected sum
with the original manifold. Each nonirreducible prime factor is the sphere
times the circle, with one of its two orientations.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint

namespace RicciFlowStacksProject.PrimeComparison
universe u

/-- Produce an actual nonempty list of oriented primes together with an
orientation-preserving diffeomorphism from its connected sum. -/
-- BEGIN READER oriented_prime_list
theorem oriented_prime_list (M : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
      L ≠ [] ∧ (∀ P ∈ L, IsPrime P) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum L).toClosedOrientedManifold M.toClosedOrientedManifold) := by
  obtain ⟨D⟩ := exists_primeDecomposition M
  exact ⟨D.factors, D.factors_nonempty, D.prime, ⟨D.reconstruction⟩⟩
-- END READER oriented_prime_list

/-- In each supplied decomposition, a reducible factor is oriented
diffeomorphic to the product with the listed or opposite orientation. -/
-- BEGIN READER nonirreducible_factor
theorem nonirreducible_factor (M : ConnectedClosedOrientedManifold.{u} 3)
    (D : PrimeDecomposition M) (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : P ∈ D.factors) (hred : ¬ IsIrreducible P) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.toClosedOrientedManifold
      sphereTwoTimesCircleLift.ulift.{0, u}.toClosedOrientedManifold) ∨
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.toClosedOrientedManifold
      sphereTwoTimesCircleLift.ulift.{0, u}.opposite.toClosedOrientedManifold) := by
  exact (isIrreducible_or_sphereTwoTimesCircle_of_isPrime (D.prime P hP)).resolve_left hred
-- END READER nonirreducible_factor

end RicciFlowStacksProject.PrimeComparison

#print axioms RicciFlowStacksProject.PrimeComparison.oriented_prime_list
#print axioms RicciFlowStacksProject.PrimeComparison.nonirreducible_factor
