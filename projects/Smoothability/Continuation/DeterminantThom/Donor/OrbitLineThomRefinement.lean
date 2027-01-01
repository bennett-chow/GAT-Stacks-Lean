/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineContractibleChart

/-! # OrbitLineThomRefinement
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.OrbitLineThomRefinement
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineFiberThom
open DifferentialGeometry.Topology ComplexLocalThomClass OrbitLineContractibleChart
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (V : Set (QuotientBase (X := X)))

/-- The SAME native total space over a genuine subset of the original quotient. -/
abbrev RefinedTotal := {p : TotalSpace ℂ (Line (X := X) n) // p.proj ∈ V}
def puncturedRefinement : Set (RefinedTotal n V) := {p | p.val.snd ≠ 0}
def fiberInclusion (q : QuotientBase (X := X)) (hq : q ∈ V) : C(Line n q, RefinedTotal n V) :=
  ⟨fun s => ⟨⟨q, s⟩, hq⟩, (FiberBundle.continuous_totalSpaceMk ℂ (Line n) q).subtype_mk _⟩
theorem fiberInclusion_mapsTo (q : QuotientBase (X := X)) (hq : q ∈ V) :
    MapsTo (fiberInclusion n V q hq) ({0}ᶜ : Set (Line n q)) (puncturedRefinement n V) :=
  fun _ hs => hs

variable (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
  [MemTrivializationAtlas e] (hV : V ⊆ e.baseSet)

def chartInclusion : C(RefinedTotal n V, OrbitLineLocalThom.ChartTotal n e) :=
  ⟨fun p => ⟨p.val, hV p.property⟩, continuous_subtype_val.subtype_mk _⟩
omit [MemTrivializationAtlas e] in
theorem chartInclusion_mapsTo : MapsTo (chartInclusion n V e hV)
    (puncturedRefinement n V) (OrbitLineLocalThom.puncturedChart n e) := fun _ hs => hs

def coordinate : C(RefinedTotal n V, ℂ) :=
  (OrbitLineLocalThom.coordinate n e).comp (chartInclusion n V e hV)
theorem coordinate_mapsTo : MapsTo (coordinate n V e hV) (puncturedRefinement n V) puncturedPlane :=
  (OrbitLineLocalThom.coordinate_mapsTo n e).comp (chartInclusion_mapsTo n V e hV)

end IndexTheory.Index.OrbitLineThomRefinement
