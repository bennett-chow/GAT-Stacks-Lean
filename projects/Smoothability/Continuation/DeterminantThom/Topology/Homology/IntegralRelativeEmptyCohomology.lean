/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeEmpty
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CohomologyVanishing

/-! # IntegralRelativeEmptyCohomology
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.IntegralRelativeEmptyCohomology
open DifferentialGeometry.Topology Set
universe u

/-- Every original relative integral cohomology group of an empty ambient
space is zero, via the pinned original empty-pair comparison. -/
theorem empty_ambient (X : Type u) [TopologicalSpace X] [IsEmpty X] (n : ℕ) (S : Set X) :
    Subsingleton (integralRelativeCohomology n S) := by
  have hS : S = ∅ := by
    ext x
    exact isEmptyElim x
  rw [hS]
  let := integralSingularCohomology_subsingleton_of_isEmpty X n
  exact (integralRelativeToAbsoluteCohomologyEmptyEquiv n X).injective.subsingleton

end IndexTheory.Index.IntegralRelativeEmptyCohomology
