/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted construction of the local inputs on the given resolution.
-/
import CrossingHeight
import CrossingParameters

/-! # Exceptional prime divisors on a fixed resolution

The data are the nonempty isomorphism locus, its full complement with
distinct component labels, and the algebraic coordinate equations there.
At a closed point off the divisor the same parameter count is imposed,
with no incident indices.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Set IsLocalRing

namespace MMPCheck.Projective

variable {M X : Scheme.{0}} {δ : Type*}
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The geometric part of a log resolution with a specified set of
exceptional components. Projective embeddings and discrepancies are
given separately. The open is the entire isomorphism locus of the map. -/
structure ResolutionCoordinates (p : M ⟶ X) (z : δ → M) (n : ℕ) : Prop where
  distinct : Function.Injective z
  nonempty : ∃ x : M, ∃ U : X.Opens, p x ∈ U ∧ IsIso (p ∣_ U)
  support : ∀ x : M, (∀ i, ¬ z i ⤳ x) ↔ ∃ U : X.Opens, p x ∈ U ∧ IsIso (p ∣_ U)
  parameters : CrossingParameters z n

/-- Construct all the open-set and local equations of the higher-dimensional
application before choosing any smooth or metric data. -/
theorem crossing_resolution [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (s : M ⟶ Sℂ) (r : X ⟶ Sℂ) [LocallyOfFiniteType s] [LocallyOfFiniteType r]
    (hs : p ≫ r = s) (z : δ → M) (n : ℕ) (hd : Order.krullDim X = ↑(n + 2 : ℕ))
    (h : ResolutionCoordinates p z (n + 2)) :
    ∃ D : δ → M.Opens,
      (∀ x : M, (∀ i, x ∈ D i) ↔ ∃ U : X.Opens, p x ∈ U ∧ IsIso (p ∣_ U)) ∧
      (∀ i, Order.coheight (z i) = 1 ∧ (D i : Set M) = (closure {z i})ᶜ) ∧
      (∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)) ∧
      crossing_equations z (n + 2) := by
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := LocallyOfFiniteType.jacobsonSpace s
  let D := fun i => (⟨(closure {z i})ᶜ, isClosed_closure.isOpen_compl⟩ : M.Opens)
  have ho (x : M) : (∀ i, x ∈ D i) ↔ ∃ U : X.Opens, p x ∈ U ∧ IsIso (p ∣_ U) := by
    rw [← h.support x]
    exact forall_congr' fun i => not_congr specializes_iff_mem_closure.symm
  obtain ⟨y, hy⟩ := h.nonempty
  have hz (i : δ) : Order.coheight (z i) = 1 ∧ (D i : Set M) = (closure {z i})ᶜ := by
    have hne : z i ≠ genericPoint M := by
      intro he
      apply (h.support y).mpr hy i
      rw [he]
      exact genericPoint_specializes y
    obtain ⟨x, hzx, hx⟩ := nonempty_inter_closedPoints
      ((singleton_nonempty (z i)).mono subset_closure) isClosed_closure.isLocallyClosed
    obtain ⟨_, _, _, _, he⟩ := h.parameters x hx
    have hx' : z i ⤳ x := specializes_iff_mem_closure.mpr hzx
    exact ⟨crossing_height (z i) x hne hx' _ (he i hx'), rfl⟩
  exact ⟨D, ho, hz, crossing_regular p s r hs z D n hd hz ho h.parameters⟩

end MMPCheck.Projective
end
