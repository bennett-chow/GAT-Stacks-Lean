/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeLowVanishing
import Continuation.DeterminantThom.Donor.OrbitLineContractibleChart
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereCohomologyVanishing

/-! # TrivialComplexLineLowVanishing
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.TrivialComplexLineLowVanishing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open OrbitLineContractibleChart ComplexLocalThomClass
variable (B : Type) [TopologicalSpace B]

/-- The actual constant nonzero section of the original product pair. -/
def sectionRetraction : C(B × ℂ, puncturedProduct B) :=
  ⟨fun p => ⟨(p.1, 1), by simp [puncturedProduct, puncturedPlane]⟩, by fun_prop⟩

/-- Straight-line motion in the full complex fiber gives an actual homotopy.
The homotopy is not required to preserve the punctured subspace. -/
def wholeHomotopy : ContinuousMap.Homotopy
    ((singularSubspaceInclusion (puncturedProduct B)).comp (sectionRetraction B))
    (ContinuousMap.id (B × ℂ)) where
  toFun p := (p.2.1, (1-p.1.val) • (1 : ℂ) + p.1.val • p.2.2)
  continuous_toFun := by fun_prop
  map_zero_left p := by simp [sectionRetraction, singularSubspaceInclusion]
  map_one_left p := by simp

/-- In the punctured product only pointwise actual paths are chosen. The
base point is fixed along each path, so no connectedness of B is used. -/
theorem subspace_joined (a : puncturedProduct B) : Joined (sectionRetraction B a.val) a := by
  let : PathConnectedSpace puncturedPlane := puncturedSpace_pathConnected_of_finrank ℂ (by simp)
  have h : Joined (a.val.1, (⟨1, by simp [puncturedPlane]⟩ : puncturedPlane))
      (a.val.1, (⟨a.val.2, a.property⟩ : puncturedPlane)) :=
    (Joined.refl a.val.1).prod (PathConnectedSpace.joined _ _)
  exact h.map (puncturedProductHomeomorph B).symm.continuous

/-- Original relative integral H⁰ and H¹ of the trivial complex line vanish
for EVERY topological base, including disconnected and empty bases. -/
theorem zero_and_one :
    Subsingleton (integralRelativeCohomology 0 (puncturedProduct B)) ∧
      Subsingleton (integralRelativeCohomology 1 (puncturedProduct B)) :=
  IntegralRelativeLowVanishing.zero_and_one (puncturedProduct B) (sectionRetraction B)
    ⟨wholeHomotopy B⟩ (subspace_joined B)

end IndexTheory.Index.TrivialComplexLineLowVanishing
