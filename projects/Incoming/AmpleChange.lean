/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import RelativeAmple
import PrincipalOrder

/-! # Relative ampleness after a principal change of divisor

The regular coordinates of each section stay fixed. All its rational
frames acquire the same power of the rational multiplier. Thus the
affine nonvanishing opens themselves stay fixed.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {D D' : X → ℤ} {t : X.functionField} (ht : t ≠ 0)
    (change : ∀ x : X, Order.coheight x = 1 → D' x = Scheme.ord t x + D x)
    {W : X.Opens} {m : ℕ}

/-- Transform each local Cartier equation for a section of -mD. -/
def InverseCoordinates.shift (c : InverseCoordinates D W m)
    (ht : t ≠ 0) (change : ∀ x : X, Order.coheight x = 1 → D' x = Scheme.ord t x + D x) :
    InverseCoordinates D' W m where
  U := c.U
  mem := c.mem
  sub := c.sub
  d i := t ^ m * c.d i
  nz i := mul_ne_zero (pow_ne_zero _ ht) (c.nz i)
  ord i y hy hc := by
    rw [ord_principal_multiple y hc ht (c.nz i), c.ord i y hy hc, change y hc, mul_add]
  a := c.a
  glue i j y hi hj := by
    rw [mul_left_comm _ (t ^ m), c.glue i j y hi hj, mul_left_comm (t ^ m)]

include ht change in
/-- The original affine basis is a basis for the shifted divisor as well.
The statement is valid for an arbitrary rational change in the canonical form. -/
theorem relative_ample_change {p : X ⟶ Y} (h : RelativelyAmpleNegative p D) :
    RelativelyAmpleNegative p D' := by
  intro y
  obtain ⟨U, b, hu, ha, hb, he, hs⟩ := h y
  refine ⟨U, b, hu, ha, hb, ?_, ?_⟩
  · intro x hx
    obtain ⟨d, hd, V, hv, ho⟩ := he x hx
    refine ⟨t ^ b * d, mul_ne_zero (pow_ne_zero _ ht) hd, V, hv, ?_⟩
    intro z hz hc
    rw [ord_principal_multiple z hc ht hd, ho z hz hc]
    simp only [change z hc, mul_add]
  · intro V hv x hx
    obtain ⟨k, c, O, hk, aff, hx, inc, eq⟩ := hs V hv x hx
    exact ⟨k, c.shift ht change, O, hk, aff, hx, inc, eq⟩

end MMPCheck.Projective
end
