/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.Ring

/-! # Invariant inner products for finite group representations

Average a supplied real inner product over a finite group of linear transformations.
The result is a positive definite inner-product core, with an explicit formula and
invariance proof. Keeping the core as data avoids silently replacing a pre-existing
norm on the representation space. No finite-dimensionality is needed.
-/

noncomputable section

namespace Representation

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℝ V]

private lemma core_inner_nonneg (c : InnerProductSpace.Core ℝ V) (v : V) :
    0 ≤ c.inner v v := by
  simpa using c.re_inner_nonneg v

/-- The average of the translates of a real inner product under a finite representation. -/
@[instance_reducible]
def averageInnerProductCore (ρ : Representation ℝ G V) (c : InnerProductSpace.Core ℝ V) :
    InnerProductSpace.Core ℝ V where
  inner v w := (Fintype.card G : ℝ)⁻¹ * ∑ g : G, c.inner (ρ g v) (ρ g w)
  conj_inner_symm v w := by
    simp only [conj_trivial]
    congr 1
    apply Finset.sum_congr rfl
    intro g hg
    simpa using c.conj_inner_symm (ρ g v) (ρ g w)
  re_inner_nonneg v := by
    simpa using mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card G)))
      (Finset.sum_nonneg fun g hg => core_inner_nonneg c (ρ g v))
  add_left v w z := by
    simp only [map_add, c.add_left, Finset.sum_add_distrib, mul_add]
  smul_left v w r := by
    simp only [map_smul, c.smul_left, conj_trivial, ← Finset.mul_sum]
    ring
  definite v hv := by
    have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hs : (∑ g : G, c.inner (ρ g v) (ρ g v)) = 0 :=
      (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hc)
    have he : c.inner (ρ 1 v) (ρ 1 v) ≤ ∑ g : G, c.inner (ρ g v) (ρ g v) :=
      Finset.single_le_sum (fun g hg => core_inner_nonneg c (ρ g v)) (Finset.mem_univ 1)
    have hzero : c.inner v v = 0 := by
      simpa only [map_one, Module.End.one_apply] using le_antisymm (hs ▸ he)
        (core_inner_nonneg c (ρ 1 v))
    exact c.definite v hzero

@[simp] theorem averageInnerProductCore_inner (ρ : Representation ℝ G V)
    (c : InnerProductSpace.Core ℝ V) (v w : V) :
    (ρ.averageInnerProductCore c).inner v w =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, c.inner (ρ g v) (ρ g w) := rfl

theorem averageInnerProductCore_invariant (ρ : Representation ℝ G V)
    (c : InnerProductSpace.Core ℝ V) (h : G) (v w : V) :
    (ρ.averageInnerProductCore c).inner (ρ h v) (ρ h w) =
      (ρ.averageInnerProductCore c).inner v w := by
  simp only [averageInnerProductCore_inner]
  congr 1
  have hs := Equiv.sum_comp (Equiv.mulRight h) (fun g => c.inner (ρ g v) (ρ g w))
  change (∑ g, c.inner (ρ (g * h) v) (ρ (g * h) w)) = _ at hs
  simpa only [map_mul, Module.End.mul_apply] using hs

/-- The identity summand controls the original squared length by the averaged one. -/
theorem inner_self_le_card_mul_averageInnerProductCore (ρ : Representation ℝ G V)
    (c : InnerProductSpace.Core ℝ V) (v : V) :
    c.inner v v ≤ (Fintype.card G : ℝ) * (ρ.averageInnerProductCore c).inner v v := by
  rw [averageInnerProductCore_inner, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  simpa only [map_one, Module.End.one_apply] using
    (Finset.single_le_sum (fun g hg => core_inner_nonneg c (ρ g v)) (Finset.mem_univ (1 : G)))

/-- Averaging preserves an inner product already invariant under the representation. -/
theorem averageInnerProductCore_inner_eq_of_invariant (ρ : Representation ℝ G V)
    (c : InnerProductSpace.Core ℝ V)
    (hc : ∀ g v w, c.inner (ρ g v) (ρ g w) = c.inner v w) (v w : V) :
    (ρ.averageInnerProductCore c).inner v w = c.inner v w := by
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [averageInnerProductCore_inner, hc, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

end Representation
