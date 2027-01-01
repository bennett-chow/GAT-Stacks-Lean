import IndexTheory.Index.OrbitPrincipalFiber
import Mathlib.Tactic.Linter

/-! Recover the original base from the orbit quotient of an actual open
surjective projection whose fibers are precisely the original orbits. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
namespace IndexTheory.Index.OrbitProjectionHomeomorph
open Set Topology
open OrbitPrincipalFiber
variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] [MulAction Circle X]
  (π : X → B) (hπ : ∀ (z : Circle) x, π (z • x) = π x)

def descend : QuotientBase (X := X) → B :=
  Quotient.lift π (by
    intro x y h
    obtain ⟨z,hz⟩ := h
    rw [← hz]
    exact hπ z y)

omit [TopologicalSpace X] [TopologicalSpace B] in
theorem descend_projection (x : X) : descend π hπ (projection x) = π x := rfl

omit [TopologicalSpace X] [TopologicalSpace B] in
theorem bijective_descend (hsurj : Function.Surjective π)
    (hfiber : ∀ x y, π x = π y → ∃ z : Circle, z • y = x) :
    Function.Bijective (descend π hπ) := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y => exact Quotient.sound (hfiber x y hab)
  · intro b
    obtain ⟨x,hx⟩ := hsurj b
    exact ⟨projection x,hx⟩

theorem continuous_descend (hc : Continuous π) : Continuous (descend π hπ) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr hc

theorem isOpenMap_descend (ho : IsOpenMap π) : IsOpenMap (descend π hπ) := by
  intro s hs
  have hi : descend π hπ '' s = π '' (projection ⁻¹' s) := by
    ext b
    constructor
    · rintro ⟨q,hq,rfl⟩
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      exact ⟨x,hq,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨projection x,hx,rfl⟩
  rw [hi]
  exact ho _ (hs.preimage continuous_quot_mk)

def homeomorph (hc : Continuous π) (ho : IsOpenMap π) (hsurj : Function.Surjective π)
    (hfiber : ∀ x y, π x = π y → ∃ z : Circle, z • y = x) :
    QuotientBase (X := X) ≃ₜ B :=
  (Equiv.ofBijective (descend π hπ) (bijective_descend π hπ hsurj hfiber)).toHomeomorphOfContinuousOpen
    (continuous_descend π hπ hc) (isOpenMap_descend π hπ ho)

theorem homeomorph_projection (hc : Continuous π) (ho : IsOpenMap π)
    (hsurj : Function.Surjective π)
    (hfiber : ∀ x y, π x = π y → ∃ z : Circle, z • y = x) (x : X) :
    homeomorph π hπ hc ho hsurj hfiber (projection x) = π x := rfl

end IndexTheory.Index.OrbitProjectionHomeomorph
#lint- only unusedArguments simpNF checkType synTaut
