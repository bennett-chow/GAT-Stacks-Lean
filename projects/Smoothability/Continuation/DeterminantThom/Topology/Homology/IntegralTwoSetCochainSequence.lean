/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralTwoSetChainExactness
import Continuation.DeterminantThom.Topology.Homology.IntegralDualExactSequence

/-! # IntegralTwoSetCochainSequence
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralTwoSetCochainSequence
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison IntegralDualExactSequence
universe u
variable {X : Type u} [TopologicalSpace X]

/-- The integral cochain sequence of the actual two-set original-chain
sequence. Its first term is the genuine small cochains, not cochains of an
assumed good-cover model. -/
def sequence (A B : Set X) : ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  dualSequence (IntegralTwoSetChainSequence.sequence A B)

/-- Exactness over Z follows from the actual free small-chain quotient. -/
theorem shortExact (A B : Set X) : (sequence A B).ShortExact :=
  shortExact_of_projective (IntegralTwoSetChainSequence.sequence A B)
    (IntegralTwoSetChainExactness.shortExact A B)
    (fun n => IntegralSmallChainSplitting.projective n (twoSetCover A B))

/-- The first cochain term is the precise small-chain dual used in the
arbitrary-subspace pair comparison. -/
theorem first_eq (A B : Set X) : (sequence A B).X₁ = smallCochains (twoSetCover A B) := rfl

/-- For an open cover, the original absolute cochain comparison to the
first term is a genuine quasi-isomorphism. -/
theorem comparison_quasiIso (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) :
    QuasiIso (IntegralSmallCochainComparison.comparison (twoSetCover A B)) := by
  apply IntegralSmallCochainComparison.comparison_quasiIso
  · intro i
    cases i with
    | false => exact hA
    | true => exact hB
  · intro x
    have hx : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩

end IndexTheory.Index.IntegralTwoSetCochainSequence
