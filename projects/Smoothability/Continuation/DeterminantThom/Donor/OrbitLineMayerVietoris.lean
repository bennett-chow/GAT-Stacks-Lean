/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineSmallPair
import Continuation.DeterminantThom.Topology.Homology.IntegralRelativeMayerVietorisTerms

/-! # OrbitLineMayerVietoris
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineMayerVietoris
open CategoryTheory CategoryTheory.Limits Set Topology Bundle OrbitPrincipalFiber
  OrbitAssociatedLine
open DifferentialGeometry.Topology OrbitLineSmallPair
open IntegralRelativeMayerVietoris IntegralRelativeMayerVietorisTerms
universe u
variable {X : Type u} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

/-- Actual native line total space above a specified original base set. -/
def totalSet (n : ℤ) (A : Set (QuotientBase (X := X))) : Set (NativeTotal (X := X) n) :=
  (fun p => p.proj) ⁻¹' A

/-- The actual two-set relative sequence for the SAME native punctured line
is short exact. For an open base cover its first term computes the original
relative integral cohomology, and the other terms are identified with the
literal local and overlap pairs. This does not yet construct a global Thom class. -/
theorem actual_sequence_and_terms (n : ℤ) (A B : Set (QuotientBase (X := X)))
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    let S := puncturedTotal (X := X) n
    let U := totalSet n A
    let V := totalSet n B
    (sequence S U V).ShortExact ∧ QuasiIso (comparison S U V) ∧
      Nonempty ((sequence S U V).X₂ ≅
        integralRelativeCochains (onSubspace U S) ⊞ integralRelativeCochains (onSubspace V S)) ∧
      Nonempty ((sequence S U V).X₃ ≅ integralRelativeCochains (onSubspace (U ∩ V) S)) := by
  intro S U V
  have hU : IsOpen U := hA.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))
  have hV : IsOpen V := hB.preimage (FiberBundle.continuous_proj ℂ (Line (X := X) n))
  have hc : U ∪ V = univ := by
    ext p
    change (p.proj ∈ A ∨ p.proj ∈ B) ↔ True
    have hp : p.proj ∈ A ∪ B := hcover.symm ▸ mem_univ p.proj
    exact iff_true_intro hp
  exact ⟨shortExact S U V, IntegralRelativeMayerVietoris.comparison_quasiIso S U V hU hV hc,
    ⟨middleIso S U V⟩, ⟨overlapIso S U V⟩⟩

end IndexTheory.Index.OrbitLineMayerVietoris
