/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the stalk of a Cartier divisor.
-/
import LocalPullback

/-! # The stalk of the line of a Cartier divisor

For a divisor with coefficients v, a rational section f is regular at x
when f times a local equation belongs to the local ring. Requiring this
for every local equation defines the module without choosing a frame.
-/

noncomputable section
open AlgebraicGeometry

namespace MMPCheck.Projective

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Rational sections regular at x, tested against all local equations.
The identification with a free module below assumes an equation exists. -/
def cartierStalk (v : X → ℤ) (x : X) : Submodule (X.presheaf.stalk x) X.functionField where
  carrier := {f | ∀ d, LocalEquation v x d → ∃ a : X.presheaf.stalk x,
    algebraMap (X.presheaf.stalk x) X.functionField a = f * d}
  zero_mem' := by
    intro d _
    exact ⟨0, by rw [map_zero, zero_mul]⟩
  add_mem' := by
    intro f g hf hg d hd
    obtain ⟨a, ha⟩ := hf d hd
    obtain ⟨b, hb⟩ := hg d hd
    exact ⟨a + b, by rw [map_add, ha, hb, add_mul]⟩
  smul_mem' := by
    intro r f hf d hd
    obtain ⟨a, ha⟩ := hf d hd
    exact ⟨r * a, by rw [map_mul, ha, Algebra.smul_def, mul_assoc]⟩

/-- The inverse of any one local equation generates the stalk. -/
theorem cartier_stalk_eq [CompactSpace X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (v : X → ℤ) (x : X) (d : X.functionField) (hd : LocalEquation v x d) :
    cartierStalk v x = Submodule.span (X.presheaf.stalk x) {d⁻¹} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨a, ha⟩ := hf d hd
    exact Submodule.mem_span_singleton.mpr
      ⟨a, by rw [Algebra.smul_def, ha, mul_inv_cancel_right₀ hd.1]⟩
  rw [Submodule.span_singleton_le_iff_mem]
  intro g hg
  obtain ⟨hd', V, hx, hv⟩ := hd
  obtain ⟨hg', W, hy, hw⟩ := hg
  let J := {a : X.Opens × X.functionField // a.2 ≠ 0 ∧
    ∀ y ∈ a.1, Order.coheight y = 1 → Scheme.ord a.2 y = v y}
  let U : J → X.Opens := fun j => j.val.1
  let q : J → X.functionField := fun j => j.val.2
  have ht := principal_units hn U q (fun j => j.property.1) v (fun j => j.property.2)
  obtain ⟨u, _, hu⟩ := ht ⟨(W, g), hg', hw⟩ ⟨(V, d), hd', hv⟩ x hy hx
  change g = algebraMap (X.presheaf.stalk x) X.functionField u * d at hu
  exact ⟨u, by rw [hu, mul_left_comm, inv_mul_cancel₀ hd', mul_one]⟩

end MMPCheck.Projective
end
