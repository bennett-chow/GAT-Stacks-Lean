import IndexTheory.Index.IntegralRelativeSubsetTransport
import IndexTheory.Index.IntegralRelativeOpenCoverLowVanishing
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralFiniteCoverLowVanishing
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralRelativeMayerVietoris IntegralRelativeSubsetTransport
variable {X : Type} [TopologicalSpace X]

/-- Low-degree vanishing on the actual restriction of the pair to A. -/
def Low (S A : Set X) : Prop :=
  Subsingleton (integralRelativeCohomology 0 (onSubspace A S)) ∧
    Subsingleton (integralRelativeCohomology 1 (onSubspace A S))

/-- Genuine relative Mayer–Vietoris combines two actual open pieces. The
nested carriers are flattened by explicit original-point homeomorphisms. -/
theorem union_low (S A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (ha : Low S A) (hb : Low S B)
    (hi : Subsingleton (integralRelativeCohomology 0 (onSubspace (A ∩ B) S))) :
    Low S (A ∪ B) := by
  let V := A ∪ B
  let A' := onSubspace V A
  let B' := onSubspace V B
  let S' := onSubspace V S
  have hc : A' ∪ B' = univ := by
    ext x
    exact iff_true_intro x.property
  have ha0 : Subsingleton (integralRelativeCohomology 0 (onSubspace A' S')) := by
    let := ha.1
    exact nested S V A subset_union_left 0
  have hb0 : Subsingleton (integralRelativeCohomology 0 (onSubspace B' S')) := by
    let := hb.1
    exact nested S V B subset_union_right 0
  have hi0 : Subsingleton (integralRelativeCohomology 0 (onSubspace (A' ∩ B') S')) := by
    let := hi
    exact nested S V (A ∩ B) (fun _ h => Or.inl h.1) 0
  have ha1 : Subsingleton (integralRelativeCohomology 1 (onSubspace A' S')) := by
    let := ha.2
    exact nested S V A subset_union_left 1
  have hb1 : Subsingleton (integralRelativeCohomology 1 (onSubspace B' S')) := by
    let := hb.2
    exact nested S V B subset_union_right 1
  exact IntegralRelativeOpenCoverLowVanishing.zero_and_one S' A' B'
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    hc ha0 hb0 hi0 ha1 hb1

/-- Finite open-cover assembly of actual relative H⁰/H¹ vanishing. Only
intersection with earlier finite unions needs H⁰ vanishing; no arbitrary
subspace hereditary claim is imposed on the total-space pair. -/
theorem finite_union {ι : Type*} (S : Set X) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hlow : ∀ i, Low S (U i))
    (hoverlap : ∀ i (s : Finset ι), Subsingleton (integralRelativeCohomology 0
      (onSubspace (U i ∩ ⋃ j ∈ s, U j) S)))
    (t : Finset ι) : Low S (⋃ i ∈ t, U i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have heq : (⋃ i ∈ (∅ : Finset ι), U i) = (∅ : Set X) := by
      ext x
      simp
    rw [heq]
    exact empty_zero_and_one S
  | @insert i t hit ih =>
    have hu : IsOpen (⋃ j ∈ t, U j) := isOpen_biUnion (fun j _ => hU j)
    have h := union_low S (U i) (⋃ j ∈ t, U j) (hU i) hu
      (hlow i) ih (hoverlap i t)
    have heq : (⋃ j ∈ insert i t, U j) = U i ∪ ⋃ j ∈ t, U j := by
      ext x
      simp
    simpa only [heq] using h

/-- A genuine finite cover computes vanishing on the original full pair,
including an empty ambient space. -/
theorem global {ι : Type*} (S : Set X) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hlow : ∀ i, Low S (U i))
    (hoverlap : ∀ i (s : Finset ι), Subsingleton (integralRelativeCohomology 0
      (onSubspace (U i ∩ ⋃ j ∈ s, U j) S)))
    (t : Finset ι) (hcover : (⋃ i ∈ t, U i) = univ) :
    Subsingleton (integralRelativeCohomology 0 S) ∧
      Subsingleton (integralRelativeCohomology 1 S) := by
  have h := finite_union S U hU hlow hoverlap t
  rw [hcover] at h
  constructor
  · let := h.1
    exact from_univ S 0
  · let := h.2
    exact from_univ S 1

end IndexTheory.Index.IntegralFiniteCoverLowVanishing
#lint- only unusedArguments simpNF checkType synTaut
