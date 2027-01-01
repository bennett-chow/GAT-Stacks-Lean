/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AdaptedInputs
import SectionContinuity

/-! # Extracting a section and passing to a common multiple

Relative generation suffices. The local-ring argument allows arbitrary
generating families. No base change theorem for global sections is needed.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

/-- If a family spans the free rank-one module with generator g, some
member is a unit times g. The coefficients are taken in the local ring. -/
theorem spanning_unit {A K : Type*} [CommRing A] [IsLocalRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    {g : K} (hg : g ≠ 0) {S : Set K} (hs : g ∈ Submodule.span A S)
    (hr : ∀ w ∈ S, ∃ a : A, algebraMap A K a * g = w) :
    ∃ w ∈ S, ∃ a : A, IsUnit a ∧ algebraMap A K a * g = w := by
  by_contra h
  have bad (w : K) (hw : w ∈ Submodule.span A S) :
      ∃ a : A, a ∈ IsLocalRing.maximalIdeal A ∧ algebraMap A K a * g = w := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha⟩ := hr w hw
      refine ⟨a, ?_, ha⟩
      exact Classical.byContradiction fun hu =>
        h ⟨w, hw, a, IsLocalRing.notMem_maximalIdeal.mp hu, ha⟩
    | zero => exact ⟨0, (IsLocalRing.maximalIdeal A).zero_mem, by rw [map_zero, zero_mul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, by rw [map_add, add_mul]⟩
    | smul a w _ hw =>
      obtain ⟨b, hb, rfl⟩ := hw
      exact ⟨a * b, Ideal.mul_mem_left _ _ hb, by rw [Algebra.smul_def, map_mul, mul_assoc]⟩
  obtain ⟨a, ha, he⟩ := bad g hs
  have ha1 : a = 1 := IsFractionRing.injective A K
    (mul_right_cancel₀ hg (he.trans (by rw [map_one, one_mul])))
  exact IsLocalRing.notMem_maximalIdeal.mpr (ha1.symm ▸ isUnit_one) ha

variable {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]

/-- Raise a generating section to a power after choosing the
local generator. The new section is regular over the same base open. -/
theorem common_generator (p : X ⟶ Y)
    (hn : ∀ y : X, IsIntegrallyClosed (X.presheaf.stalk y))
    (v : X → ℤ) (ℓ : ℕ) (d : X → X.functionField)
    (hd : ∀ y, LocalEquation (fun l => (ℓ : ℤ) * v l) y (d y))
    (x : X) (h : GeneratesOver p v ℓ x) (b : ℕ) :
    ∃ (U : Y.Opens) (k : ℕ) (w : X.functionField),
      p x ∈ U ∧ 0 < k ∧
      (∀ y : X, p y ∈ U → w ∈ cartierStalk (fun l => -((ℓ * (k * b) : ℕ) : ℤ) * v l) y) ∧
      ∃ a : X.presheaf.stalk x, IsUnit a ∧
        algebraMap _ X.functionField a = w / d x ^ (k * b) := by
  obtain ⟨U, k, hx, hk, hspan⟩ := h
  let S := {w : X.functionField | ∀ y : X, p y ∈ U →
    w ∈ cartierStalk (fun l => -((ℓ * k : ℕ) : ℤ) * v l) y}
  have eq (y : X) (k : ℕ) :
      cartierStalk (fun l => -((ℓ * k : ℕ) : ℤ) * v l) y =
        Submodule.span (X.presheaf.stalk y) {d y ^ k} := by
    rw [cartier_stalk_eq hn _ y _ (inverse_equation (hd y) k rfl), inv_inv]
  have hs : d x ^ k ∈ Submodule.span (X.presheaf.stalk x) S := by
    apply hspan
    rw [eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hr (w) (hw : w ∈ S) (y : X) (hy : p y ∈ U) :
      ∃ a : X.presheaf.stalk y, algebraMap _ X.functionField a * d y ^ k = w := by
    have hm := hw y hy
    rw [eq] at hm
    exact Submodule.mem_span_singleton.mp hm
  obtain ⟨w, hw, a, ha, hw'⟩ :=
    spanning_unit (pow_ne_zero k (hd x).1) hs (fun w h => hr w h x hx)
  refine ⟨U, k, w ^ b, hx, hk, ?_, a ^ b, ha.pow b, ?_⟩
  · intro y hy
    obtain ⟨c, hc⟩ := hr w hw y hy
    rw [eq]
    refine Submodule.mem_span_singleton.mpr ⟨c ^ b, ?_⟩
    rw [Algebra.smul_def, map_pow, pow_mul, ← mul_pow, hc]
  · rw [eq_div_iff (pow_ne_zero _ (hd x).1), map_pow, pow_mul, ← mul_pow, hw']

end MMPCheck.Projective
end
