/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.CenterQuotient
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Orthogonal quotient metrics on finite-dimensional Lie algebras

The quotient core is constructed from the ordinary orthogonal quotient inner
product. Projection decreases norm and the bilinear bracket constant is
preserved. No compatible splitting of the Lie bracket is assumed.
-/

noncomputable section
namespace LieIdeal
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [c : InnerProductSpace.Core ℝ L]
attribute [local instance] InnerProductSpace.Core.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
private local instance : NormedSpace ℝ L := InnerProductSpace.toNormedSpace
private local instance (I : LieIdeal ℝ L) : IsClosed (I.toSubmodule : Set L) :=
  I.toSubmodule.closed_of_finiteDimensional
private local instance (I : LieIdeal ℝ L) : NormedAddCommGroup (L ⧸ I) :=
  inferInstanceAs (NormedAddCommGroup (L ⧸ I.toSubmodule))
private local instance (I : LieIdeal ℝ L) : InnerProductSpace ℝ (L ⧸ I) :=
  inferInstanceAs (InnerProductSpace ℝ (L ⧸ I.toSubmodule))

/-- The positive inner-product core obtained from the orthogonal quotient metric. -/
@[instance_reducible]
def quotientInnerProductCore (I : LieIdeal ℝ L) : InnerProductSpace.Core ℝ (L ⧸ I) :=
  InnerProductSpace.toCore

theorem sqrt_quotientInnerProductCore_inner_self (I : LieIdeal ℝ L) (x : L ⧸ I) :
    Real.sqrt (I.quotientInnerProductCore.inner x x) = ‖x‖ :=
  (norm_eq_sqrt_real_inner x).symm

/-- Projection to the quotient decreases the norm defined by the constructed core. -/
theorem sqrt_quotientInnerProductCore_mk_le (I : LieIdeal ℝ L) (x : L) :
    Real.sqrt (I.quotientInnerProductCore.inner (I.quotientLieHom x)
      (I.quotientLieHom x)) ≤ ‖x‖ := by
  rw [sqrt_quotientInnerProductCore_inner_self]
  exact Submodule.Quotient.norm_mk_le I.toSubmodule x

/-- Orthogonal representatives show that passage to a Lie-ideal quotient preserves
any bilinear norm bound for the bracket. -/
theorem quotientInnerProductCore_lie_le (I : LieIdeal ℝ L) {κ : ℝ}
    (hbracket : ∀ x y : L, ‖⁅x, y⁆‖ ≤ κ * ‖x‖ * ‖y‖) (x y : L ⧸ I) :
    Real.sqrt (I.quotientInnerProductCore.inner ⁅x, y⁆ ⁅x, y⁆) ≤
      κ * Real.sqrt (I.quotientInnerProductCore.inner x x) *
        Real.sqrt (I.quotientInnerProductCore.inner y y) := by
  simp only [sqrt_quotientInnerProductCore_inner_self]
  let e := I.toSubmodule.quotientEquivOrthogonal
  have hm (z : L ⧸ I) : I.quotientLieHom (e z).val = z := by
    exact e.symm_apply_apply z
  have hn (z : L ⧸ I) : ‖(e z).val‖ = ‖z‖ := e.norm_map z
  calc
    ‖⁅x, y⁆‖ = ‖I.quotientLieHom ⁅(e x).val, (e y).val⁆‖ := by
      rw [LieHom.map_lie, hm, hm]
    _ ≤ ‖⁅(e x).val, (e y).val⁆‖ := Submodule.Quotient.norm_mk_le _ _
    _ ≤ κ * ‖(e x).val‖ * ‖(e y).val‖ := hbracket _ _
    _ = κ * ‖x‖ * ‖y‖ := by rw [hn, hn]
end LieIdeal
