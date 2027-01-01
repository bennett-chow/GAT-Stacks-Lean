/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitAssociatedLine
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCochains

/-! # OrbitLineEulerPullback
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.OrbitLineEulerPullback
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open DifferentialGeometry.Topology
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Actual complement of the zero section on the entire native associated line. -/
def puncturedTotal (n : ℤ) : Set (TotalSpace ℂ (Line (X := X) n)) := {p | p.snd ≠ 0}

/-- The actual continuous zero section of the original native complex line. -/
def zeroSectionMap (n : ℤ) : C(QuotientBase (X := X), TotalSpace ℂ (Line (X := X) n)) :=
  ⟨Bundle.zeroSection ℂ (Line n), Bundle.Trivialization.continuous_zeroSection ℂ⟩

end IndexTheory.Index.OrbitLineEulerPullback
