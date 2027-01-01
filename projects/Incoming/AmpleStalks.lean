/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import RelativeAmple
import SectionContinuity

/-! # A relative anticanonical section in the actual rational line

The generic point compares the regular coefficients on all charts.
Take a power only after choosing the section nonvanishing at the point.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {W : X.Opens} {D : X → ℤ} {m : ℕ} (c : InverseCoordinates D W m)

/-- The local coefficients define a single rational function. -/
theorem InverseCoordinates.rational (x : W) :
    ∃ w : X.functionField, ∀ y : W,
      algebraMap (X.presheaf.stalk y.val) X.functionField
        (X.presheaf.germ (c.U y) y.val (c.mem y) (c.a y)) * c.d y = w := by
  have hg (y : W) : genericPoint X ∈ c.U y :=
    (genericPoint_specializes y.val).mem_open (c.U y).isOpen (c.mem y)
  have : Nonempty (c.U x) := ⟨⟨x.val, c.mem x⟩⟩
  refine ⟨X.germToFunctionField (c.U x) (c.a x) * c.d x, fun y => ?_⟩
  have : Nonempty (c.U y) := ⟨⟨y.val, c.mem y⟩⟩
  have h := c.glue y x (genericPoint X) (hg y) (hg x)
  rw [X.algebraMap_germ_eq_germToFunctionField (hg y),
    X.algebraMap_germ_eq_germToFunctionField (hg x)] at h
  rw [X.algebraMap_germ_eq_germToFunctionField (c.mem y)]
  exact h

variable [CompactSpace X]

/-- The power w^ℓ is regular everywhere on W and generates the stalk
at a point where the coordinate is a unit. -/
theorem InverseCoordinates.generation
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {v : X → ℤ} (hv : ∀ x : X, Order.coheight x = 1 → D x = v x)
    (ℓ : ℕ) {x : X} (hx : x ∈ c.nonzeroLocus) :
    let A := fun y => -((ℓ * m : ℕ) : ℤ) * v y
    cartierStalk A x ≤ Submodule.span (X.presheaf.stalk x)
      {w : X.functionField | ∀ y ∈ W, w ∈ cartierStalk A y} := by
  intro A
  obtain ⟨hx, hu⟩ := hx
  obtain ⟨w, hw⟩ := c.rational ⟨x, hx⟩
  let a (i : W) := X.presheaf.germ (c.U i) i.val (c.mem i) (c.a i)
  have stalk (i : W) : cartierStalk A i.val =
      Submodule.span (X.presheaf.stalk i.val) {c.d i ^ ℓ} := by
    have eq : LocalEquation (fun y => (m : ℤ) * v y) i.val (c.d i) := by
      refine ⟨c.nz i, c.U i, c.mem i, fun y hy h => ?_⟩
      rw [c.ord i y hy h, hv y h]
    have he := inverse_equation eq ℓ (Nat.mul_comm m ℓ)
    rw [cartier_stalk_eq hn A i.val _ he, inv_inv]
  have ident (i : W) : a i ^ ℓ • (c.d i ^ ℓ) = w ^ ℓ := by
    rw [Algebra.smul_def, map_pow, ← mul_pow, hw i]
  have mem : w ^ ℓ ∈ Submodule.span (X.presheaf.stalk x)
      {z : X.functionField | ∀ y ∈ W, z ∈ cartierStalk A y} := by
    apply Submodule.subset_span
    intro y hy
    rw [stalk ⟨y, hy⟩]
    exact Submodule.mem_span_singleton.mpr ⟨_, ident ⟨y, hy⟩⟩
  let i : W := ⟨x, hx⟩
  have u : IsUnit (a i ^ ℓ) := hu.pow ℓ
  rw [stalk ⟨x, hx⟩, Submodule.span_singleton_le_iff_mem]
  obtain ⟨b, hb⟩ := u
  have h' := ident i
  rw [← hb] at h'
  rw [← h'] at mem
  exact (Submodule.smul_mem_iff_of_isUnit _ b.isUnit).mp mem

/-- Apply the affine basis condition to the whole inverse image of one
base open. The local section can vary with the scheme point. -/
theorem ample_to_stalks : AmpleToStalks := by
  intro X Y _ _ _ p D v hn hv ample ℓ _ x
  obtain ⟨U, m, hx, _, hm, _, basis⟩ := ample (p x)
  obtain ⟨k, c, O, hk, _, ho, _, eq⟩ := basis (p ⁻¹ᵁ U) le_rfl x hx
  have h : x ∈ c.nonzeroLocus := by rw [eq]; exact ho
  exact ⟨U, m * k, hx, Nat.mul_pos hm hk, c.generation hn hv ℓ h⟩

end MMPCheck.Projective
end
