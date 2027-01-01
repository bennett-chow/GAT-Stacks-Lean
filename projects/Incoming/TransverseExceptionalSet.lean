/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted description of the resolution by its exceptional set.
-/
import ExceptionalSet
import SmoothRegular

/-! # Simple normal crossings on the exceptional set

Use the algebraic definition by independent differentials of equations
for the components through each closed point of the smooth variety.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace MMPCheck.Projective

variable {M X : Scheme.{0}}
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- For each closed point, require local equations for the reduced
exceptional components through it with independent cotangent classes. -/
def ExceptionalCrossings (p : M ⟶ X) : Prop :=
  ∀ x : M, IsClosed {x} →
    let R := M.presheaf.stalk x
    let z := exceptionalPrime p
    ∃ a : {i // z i ⤳ x} → maximalIdeal R,
      LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (a i)) ∧
      ∀ i, ∀ hi : z i ⤳ x, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {(a ⟨i, hi⟩ : R)}

/-- The inverse image of a nonempty isomorphism open is nonempty. -/
theorem resolution_nonempty (p : M ⟶ X)
    (h : ∃ O : X.Opens, Nonempty O ∧ IsIso (p ∣_ O)) :
    ∃ x : M, ∃ O : X.Opens, p x ∈ O ∧ IsIso (p ∣_ O) := by
  obtain ⟨O, ⟨y⟩, hi⟩ := h
  let x : p ⁻¹ᵁ O := inv (p ∣_ O) y
  exact ⟨x.val, O, x.property, hi⟩

/-- In the presence of smoothness and the birational open, the crossing
condition is equivalent to the full list of resolution coordinates. -/
theorem smooth_resolution_iff [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (s : M ⟶ Sℂ) (r : X ⟶ Sℂ)
    [AlgebraicGeometry.Smooth s] [LocallyOfFiniteType r] (hs : p ≫ r = s)
    (ho : ∃ O : X.Opens, Nonempty O ∧ IsIso (p ∣_ O))
    (n : ℕ) (hd : Order.krullDim X = ↑(n + 2 : ℕ)) :
    ExceptionalCrossings p ↔ ResolutionCoordinates p (exceptionalPrime p) (n + 2) := by
  rw [← transverse_iff_coordinates p s r hs (exceptionalPrime p) n hd]
  exact ⟨fun hc => ⟨exceptional_injective p, resolution_nonempty p ho,
    exceptional_support p, smooth_closed_regular s, hc⟩, fun h => h.transverse⟩

end MMPCheck.Projective
end
