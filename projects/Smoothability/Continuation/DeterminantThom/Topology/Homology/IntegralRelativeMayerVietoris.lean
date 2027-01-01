/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralTwoSetCochainSequence
import Continuation.DeterminantThom.Topology.Homology.IntegralTwoSetChainNaturality
import Continuation.DeterminantThom.Topology.Homology.IntegralCompatibleRelativeCochains
import Continuation.DeterminantThom.Topology.Homology.KernelShortExact

/-! # IntegralRelativeMayerVietoris
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralRelativeMayerVietoris
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallCochainComparison IntegralDualExactSequence
universe u

/-- Contravariant integral dual of a genuine short-chain-sequence map. -/
def dualSequenceMap {S T : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ)} (φ : S ⟶ T) :
    dualSequence T ⟶ dualSequence S :=
  ((((linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).mapHomologicalComplex
    (ComplexShape.down ℕ).symm).mapShortComplex).map
    ((HomologicalComplex.opFunctor (ModuleCat.{u} ℤ) (.down ℕ)).mapShortComplex.map
      (ShortComplex.opMap φ))

variable {X : Type u} [TopologicalSpace X]

/-- The actual carrier restricted to the original subspace S. -/
def onSubspace (S A : Set X) : Set S := Subtype.val ⁻¹' A

/-- Restriction of the entire original two-set cochain sequence to S,
using the genuine maps of all three chain terms. -/
def restrictionRow (S A B : Set X) :
    IntegralTwoSetCochainSequence.sequence A B ⟶
      IntegralTwoSetCochainSequence.sequence (onSubspace S A) (onSubspace S B) :=
  dualSequenceMap (IntegralTwoSetChainNaturality.map (singularSubspaceInclusion S)
    (show MapsTo (singularSubspaceInclusion S) (onSubspace S A) A from fun _ h => h)
    (show MapsTo (singularSubspaceInclusion S) (onSubspace S B) B from fun _ h => h))

/-- The source two-set cover on S maps into the original two-set cover on X. -/
theorem cover_maps (S A B : Set X) :
    ∀ i, ∃ j, MapsTo (singularSubspaceInclusion S)
      (twoSetCover (onSubspace S A) (onSubspace S B) i) (twoSetCover A B j) :=
  IntegralTwoSetChainNaturality.cover_maps (singularSubspaceInclusion S)
    (fun _ h => h) (fun _ h => h)

/-- The first restriction is exactly the actual compatible-cover restriction. -/
theorem first_restriction (S A B : Set X) :
    (restrictionRow S A B).τ₁ = IntegralCompatibleRelativeCochains.restriction S
      (twoSetCover A B) (twoSetCover (onSubspace S A) (onSubspace S B)) (cover_maps S A B) := rfl

/-- The first vertical map is genuinely epi over Z, by the actual degreewise
extensions. This is the premise needed by the kernel-sequence snake argument. -/
theorem first_epi (S A B : Set X) : Epi (restrictionRow S A B).τ₁ := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  apply (ModuleCat.epi_iff_surjective _).mpr
  exact IntegralCompatibleRelativeCochains.restriction_surjective S (twoSetCover A B)
    (twoSetCover (onSubspace S A) (onSubspace S B)) (cover_maps S A B) n

/-- The actual relative two-set cochain sequence, as the kernel of
restriction to the original subspace in the genuine absolute sequence. -/
def sequence (S A B : Set X) : ShortComplex (CochainComplex (ModuleCat.{u} ℤ) ℕ) :=
  kernel (restrictionRow S A B)

/-- This actual relative kernel sequence is short exact over Z. Its terms
and maps are constructed; no relative Mayer–Vietoris exactness is assumed. -/
theorem shortExact (S A B : Set X) : (sequence S A B).ShortExact := by
  have : Epi (restrictionRow S A B).τ₁ := first_epi S A B
  exact KernelShortExact.kernel_shortExact (restrictionRow S A B)
    (IntegralTwoSetCochainSequence.shortExact A B)
    (IntegralTwoSetCochainSequence.shortExact (onSubspace S A) (onSubspace S B))

/-- The first term is the actual compatible-cover relative cochain model,
via preservation of the genuine kernel by projection to the first term. -/
def firstIso (S A B : Set X) :
    (sequence S A B).X₁ ≅ IntegralCompatibleRelativeCochains.relative S
      (twoSetCover A B) (twoSetCover (onSubspace S A) (onSubspace S B)) (cover_maps S A B) :=
  PreservesKernel.iso ShortComplex.π₁ (restrictionRow S A B)

/-- Restriction of literal original relative cochains into the first term
of the actual relative two-set sequence. -/
def comparison (S A B : Set X) : integralRelativeCochains S ⟶ (sequence S A B).X₁ :=
  IntegralCompatibleRelativeCochains.comparison S (twoSetCover A B)
    (twoSetCover (onSubspace S A) (onSubspace S B)) (cover_maps S A B) ≫ (firstIso S A B).inv

/-- For an actual open cover of X, the first term computes the ORIGINAL
relative integral cohomology of (X, S), with no good-cover hypothesis. -/
theorem comparison_quasiIso (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) : QuasiIso (comparison S A B) := by
  have hU : ∀ i, IsOpen (twoSetCover A B i) := by
    intro i; cases i with
    | false => exact hA
    | true => exact hB
  have hcU : ∀ x, ∃ i, x ∈ twoSetCover A B i := by
    intro x
    have hx : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  have hV : ∀ i, IsOpen (twoSetCover (onSubspace S A) (onSubspace S B) i) := by
    intro i; cases i with
    | false => exact hA.preimage continuous_subtype_val
    | true => exact hB.preimage continuous_subtype_val
  have hcV : ∀ x : S, ∃ i, x ∈ twoSetCover (onSubspace S A) (onSubspace S B) i := by
    intro x
    obtain ⟨i, hi⟩ := hcU x.val
    cases i with
    | false => exact ⟨false, hi⟩
    | true => exact ⟨true, hi⟩
  have := IntegralCompatibleRelativeCochains.comparison_quasiIso S (twoSetCover A B)
    (twoSetCover (onSubspace S A) (onSubspace S B)) (cover_maps S A B) hU hcU hV hcV
  exact inferInstanceAs (QuasiIso
    (IntegralCompatibleRelativeCochains.comparison S (twoSetCover A B)
      (twoSetCover (onSubspace S A) (onSubspace S B)) (cover_maps S A B) ≫ (firstIso S A B).inv))

end IndexTheory.Index.IntegralRelativeMayerVietoris
