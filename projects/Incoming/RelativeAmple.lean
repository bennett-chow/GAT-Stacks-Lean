/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AdaptedInputs

/-! # Relative ampleness in Cartier coordinates

On an affine base open take the usual basis of affine nonvanishing
opens of sections of positive powers of a Cartier multiple of -K.
Record those sections by regular functions in local frames. There is
no hypothesis about a global rational coefficient or a shared power
with the Cartier multiple defining the adapted density.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Coordinates of a section of -mD on W. The equation d of mD is
the frame for -mD. Equality on overlaps takes place in the rational line.
Each open in the cover is indexed by a point that it contains. -/
structure InverseCoordinates (D : X → ℤ) (W : X.Opens) (m : ℕ) where
  U : W → X.Opens
  mem : ∀ i, i.val ∈ U i
  sub : ∀ i, U i ≤ W
  d : W → X.functionField
  nz : ∀ i, d i ≠ 0
  ord : ∀ i, ∀ y ∈ U i, Order.coheight y = 1 → Scheme.ord (d i) y = (m : ℤ) * D y
  a : ∀ i, Γ(X, U i)
  glue : ∀ i j y (hi : y ∈ U i) (hj : y ∈ U j),
    algebraMap (X.presheaf.stalk y) X.functionField
      (X.presheaf.germ (U i) y hi (a i)) * d i =
    algebraMap (X.presheaf.stalk y) X.functionField
      (X.presheaf.germ (U j) y hj (a j)) * d j

/-- Nonvanishing is tested in the actual local trivialization at x. -/
def InverseCoordinates.nonzeroLocus {D : X → ℤ} {W : X.Opens} {m : ℕ}
    (c : InverseCoordinates D W m) : Set X :=
  {x | ∃ hx : x ∈ W, IsUnit (X.presheaf.germ (c.U ⟨x, hx⟩) x (c.mem ⟨x, hx⟩) (c.a ⟨x, hx⟩))}

/-- The affine-basis definition of relative ampleness for the negative
of a Q-Cartier divisor. One may vary the Cartier index with the base open. -/
def RelativelyAmpleNegative (p : X ⟶ Y) (D : X → ℤ) : Prop :=
  ∀ y : Y, ∃ (U : Y.Opens) (m : ℕ), y ∈ U ∧ IsAffineOpen U ∧ 0 < m ∧
    (∀ x : X, p x ∈ U → ∃ d, LocalEquation (fun z => (m : ℤ) * D z) x d) ∧
    ∀ (V : X.Opens), V ≤ p ⁻¹ᵁ U → ∀ x ∈ V,
      ∃ (k : ℕ) (c : InverseCoordinates D (p ⁻¹ᵁ U) (m * k)) (O : X.Opens),
        0 < k ∧ IsAffineOpen O ∧ x ∈ O ∧ O ≤ V ∧ c.nonzeroLocus = (O : Set X)

/-- Relative generation for an arbitrary positive index. The divisor
coefficients need agree only at the prime divisors. -/
def AmpleToStalks : Prop :=
  ∀ {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (p : X ⟶ Y) (D v : X → ℤ), (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ x : X, Order.coheight x = 1 → D x = v x) →
    RelativelyAmpleNegative p D → ∀ ℓ : ℕ, 0 < ℓ → ∀ x : X, GeneratesOver p v ℓ x

end MMPCheck.Projective
end
