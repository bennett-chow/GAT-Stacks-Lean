/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted input comparison for the incoming resolution.
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Restrict

/-! # Test the inverse isomorphism locus at the actual points over the base -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

/-- In a Jacobson space every nonempty difference of two opens contains a closed point. -/
theorem open_inclusion_of_closed_points {Z : Type*} [TopologicalSpace Z] [JacobsonSpace Z]
    {U V : Set Z} (hu : IsOpen U) (hv : IsOpen V)
    (h : ∀ x, IsClosed {x} → x ∈ U → x ∈ V) : U ⊆ V := by
  intro x hx
  by_contra h'
  obtain ⟨y, ⟨hy, hy'⟩, hc⟩ := nonempty_inter_closedPoints (Z := U ∩ Vᶜ)
    ⟨x, hx, h'⟩ (hu.isLocallyClosed.inter hv.isClosed_compl.isLocallyClosed)
  exact hy' (h y hc hy)

/-- A comparison on all points over an algebraically closed base suffices for
the scheme-point biconditional in LinearContract. The isomorphism over an open
is still a scheme isomorphism on the full inverse image. -/
theorem resolution_open_of_points {K : Type} [Field K] [IsAlgClosed K]
    {M X : Scheme.{0}} (s : M ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s]
    (p : M ⟶ X) {δ : Type*} [Finite δ] (D : δ → M.Opens)
    (h : ∀ y : {g : Spec (CommRingCat.of K) ⟶ M // g ≫ s = 𝟙 _},
      let x := y.val (IsLocalRing.closedPoint K)
      (∀ i, x ∈ D i) ↔ ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O)) :
    ∀ x : M, (∀ i, x ∈ D i) ↔ ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O) := by
  have := LocallyOfFiniteType.jacobsonSpace s
  let U := ⋂ i, (D i : Set M)
  let V := {x : M | ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O)}
  have hu : IsOpen U := isOpen_iInter_of_finite fun i => (D i).isOpen
  have hv : IsOpen V := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨O, hx, ho⟩
    exact ⟨p ⁻¹' (O : Set X), fun _ hy => ⟨O, hy, ho⟩, O.isOpen.preimage p.continuous, hx⟩
  have hc (x : M) (hx : IsClosed {x}) : x ∈ U ↔ x ∈ V := by
    obtain ⟨y, hy⟩ := (pointEquivClosedPoint s).surjective ⟨x, hx⟩
    have he : y.val (IsLocalRing.closedPoint K) = x := congrArg Subtype.val hy
    subst x
    exact Set.mem_iInter.trans (h y)
  have huv : U = V := Set.Subset.antisymm
    (open_inclusion_of_closed_points hu hv fun x hx => (hc x hx).mp)
    (open_inclusion_of_closed_points hv hu fun x hx => (hc x hx).mpr)
  intro x
  change (∀ i, x ∈ D i) ↔ x ∈ V
  rw [← huv]
  exact Set.mem_iInter.symm

end MMPCheck.Projective
end
