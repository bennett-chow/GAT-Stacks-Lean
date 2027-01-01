/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineFiberThom
import Continuation.DeterminantThom.Donor.OrbitLineEulerPullback

/-! # OrbitLineThomNormalization
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.OrbitLineThomNormalization
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineFiberThom
open DifferentialGeometry.Topology OrbitLineEulerPullback
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

def fiberInclusion (n : ℤ) (q : QuotientBase (X := X)) :
    C(Line n q, TotalSpace ℂ (Line (X := X) n)) :=
  ⟨fun s => ⟨q, s⟩, FiberBundle.continuous_totalSpaceMk ℂ (Line n) q⟩

theorem fiberInclusion_mapsTo (n : ℤ) (q : QuotientBase (X := X)) :
    MapsTo (fiberInclusion n q) ({0}ᶜ : Set (Line n q)) (puncturedTotal n) := fun _ hs => hs

/-- A precise normalization PROPERTY of an explicitly supplied GLOBAL integral
relative class. No existence or uniqueness of such a class is assumed by this definition. -/
def IsNormalized (n : ℤ) (τ : integralRelativeCohomology 2 (puncturedTotal (X := X) n)) : Prop :=
  ∀ q : QuotientBase (X := X), integralRelativeCohomologyMap 2
    (fiberInclusion n q) (fiberInclusion_mapsTo n q) τ = fiberClass n q

end IndexTheory.Index.OrbitLineThomNormalization
