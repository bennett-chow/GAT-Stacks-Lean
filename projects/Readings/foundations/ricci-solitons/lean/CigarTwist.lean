/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # Quotients of a cigar times a line

The product description and the form of the lifted soliton field are
geometric inputs. Use freeness on the tip axis and finiteness on compact
segments there. Then track the angular field and the radial potential.
-/

open Real Set

namespace RicciFlow.Geometry.CigarTwist

variable {Γ : Type*} [Group Γ]

structure Axis (Γ : Type*) [Group Γ] where
  shift : Γ → ℝ
  law : ∀ g h, shift (g * h) = shift g + shift h
  faithful : Function.Injective shift
  proper : ∀ a : ℝ, {g | 0 < shift g ∧ shift g ≤ a}.Finite

variable (A : Axis Γ)

private theorem identity : A.shift 1 = 0 := by
  have := A.law 1 1
  rw [one_mul] at this
  linarith

private theorem reverse (g : Γ) : A.shift g⁻¹ = -A.shift g := by
  have := A.law g g⁻¹
  rw [mul_inv_cancel, identity] at this
  linarith

-- BEGIN READER no_line_flip
theorem no_line_flip (a : ℝ) : ∃ z : ℝ, a - z = z := by
  exact ⟨a / 2, by ring⟩
-- END READER no_line_flip

-- BEGIN READER powers
theorem powers (g : Γ) (n : ℤ) : A.shift (g ^ n) = n * A.shift g := by
  induction n using Int.induction_on with
  | zero => simp [identity]
  | succ i ih =>
    rw [zpow_add, zpow_one, A.law, ih, Int.cast_add, Int.cast_one, add_mul, one_mul]
  | pred i ih =>
    rw [zpow_sub, zpow_one, A.law, reverse, ih, Int.cast_sub, Int.cast_one,
      sub_mul, one_mul, sub_eq_add_neg]
-- END READER powers

-- BEGIN READER shortest
theorem shortest [Nontrivial Γ] :
    ∃ g, 0 < A.shift g ∧ ∀ h, 0 < A.shift h → A.shift g ≤ A.shift h := by
  obtain ⟨k, hk⟩ := exists_ne (1 : Γ)
  have hh := A.faithful.ne hk
  rw [identity] at hh
  obtain ⟨j, hj⟩ : ∃ j, 0 < A.shift j := by
    rcases lt_or_gt_of_ne hh with h | h
    · exact ⟨k⁻¹, by rw [reverse]; linarith⟩
    exact ⟨k, h⟩
  have hc := ((A.proper (A.shift j)).image A.shift).isCompact
  obtain ⟨_, ⟨g, hg, rfl⟩, hm⟩ := hc.exists_isMinOn
    ⟨_, j, ⟨hj, le_rfl⟩, rfl⟩ continuousOn_id
  refine ⟨g, hg.1, fun h hp => ?_⟩
  rcases le_total (A.shift h) (A.shift j) with hs | hs
  · exact hm (show A.shift h ∈ A.shift '' {a | 0 < A.shift a ∧ A.shift a ≤ A.shift j}
      from ⟨h, ⟨hp, hs⟩, rfl⟩)
  exact hg.2.trans hs
-- END READER shortest

-- BEGIN READER cyclic
theorem cyclic [Nontrivial Γ] :
    ∃ g, 0 < A.shift g ∧ ∀ h, ∃! n : ℤ, g ^ n = h := by
  obtain ⟨g, hg, hmin⟩ := shortest A
  refine ⟨g, hg, fun h => ?_⟩
  let n := ⌊A.shift h / A.shift g⌋
  have hl : ↑n * A.shift g ≤ A.shift h := (le_div_iff₀ hg).mp (Int.floor_le _)
  have hu : A.shift h < (↑n + 1) * A.shift g :=
    (div_lt_iff₀ hg).mp (Int.lt_floor_add_one _)
  have he : A.shift (g ^ n) = A.shift h := by
    rw [powers]
    apply le_antisymm hl
    by_contra! ht
    have hp : 0 < A.shift (h * (g ^ n)⁻¹) := by
      rw [A.law, reverse, powers]
      linarith
    have hk := hmin _ hp
    rw [A.law, reverse, powers] at hk
    linarith
  refine ⟨n, A.faithful he, fun m hm => ?_⟩
  rw [← hm, powers, powers] at he
  exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ hg.ne' he.symm)
-- END READER cyclic

structure Twist where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  first : a ^ 2 + c ^ 2 = 1
  second : b ^ 2 + d ^ 2 = 1
  orth : a * b + c * d = 0

noncomputable section

variable (T : Twist)

def det : ℝ := T.a * T.d - T.b * T.c

def move (x y : ℝ) : ℝ × ℝ := (T.a * x + T.b * y, T.c * x + T.d * y)

def angular (β x y : ℝ) : ℝ × ℝ := (-β * y, β * x)

def invariant (β : ℝ) : Prop :=
  ∀ x y, move T (-β * y) (β * x) = angular β (move T x y).1 (move T x y).2

def potential (k x y z : ℝ) : ℝ := -log (1 + (x ^ 2 + y ^ 2)) + k * z

-- BEGIN READER radius_sq
theorem radius_sq (x y : ℝ) :
    (move T x y).1 ^ 2 + (move T x y).2 ^ 2 = x ^ 2 + y ^ 2 := by
  simp only [move]
  linear_combination x ^ 2 * T.first + y ^ 2 * T.second + 2 * x * y * T.orth
-- END READER radius_sq

-- BEGIN READER orientation
theorem orientation : det T = 1 ∨ det T = -1 := by
  have he : det T ^ 2 = 1 := by
    unfold det
    linear_combination (T.b ^ 2 + T.d ^ 2) * T.first + T.second -
      (T.a * T.b + T.c * T.d) * T.orth
  exact sq_eq_one_iff.mp he
-- END READER orientation

-- BEGIN READER transport
theorem transport (β x y : ℝ) :
    move T (-β * y) (β * x) =
      angular (det T * β) (move T x y).1 (move T x y).2 := by
  have ha : det T * T.a = T.d := by
    unfold det
    linear_combination T.d * T.first - T.c * T.orth
  have hb : det T * T.b = -T.c := by
    unfold det
    linear_combination T.d * T.orth - T.c * T.second
  have hc : det T * T.c = -T.b := by
    unfold det
    linear_combination T.a * T.orth - T.b * T.first
  have hd : det T * T.d = T.a := by
    unfold det
    linear_combination T.a * T.second - T.b * T.orth
  simp only [move, angular, Prod.mk.injEq]
  constructor
  · linear_combination β * x * hc + β * y * hd
  linear_combination -β * x * ha - β * y * hb
-- END READER transport

-- BEGIN READER descends
theorem descends (β : ℝ) : invariant T β ↔ det T = 1 ∨ β = 0 := by
  constructor
  · intro hin
    have h := hin 1 0
    rw [transport] at h
    simp only [move, angular, mul_one, mul_zero, add_zero, Prod.mk.injEq] at h
    have he : (det T - 1) * β = 0 := by
      linear_combination -T.c * h.1 + T.a * h.2 - ((det T - 1) * β) * T.first
    exact (mul_eq_zero.mp he).imp_left sub_eq_zero.mp
  rintro (he | he) x y <;> rw [transport] <;> simp [he]
-- END READER descends

-- BEGIN READER increment
theorem increment (k x y z L : ℝ) :
    potential k (move T x y).1 (move T x y).2 (z + L) - potential k x y z = k * L := by
  unfold potential
  rw [radius_sq]
  ring
-- END READER increment

-- BEGIN READER single_valued
theorem single_valued (k : ℝ) {L : ℝ} (hL : 0 < L) :
    (∀ x y z, potential k (move T x y).1 (move T x y).2 (z + L) = potential k x y z) ↔
      k = 0 := by
  constructor
  · intro h
    have he := increment T k 0 0 0 L
    rw [h, sub_self] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hL.ne'
  intro h x y z
  apply sub_eq_zero.mp
  rw [increment, h, zero_mul]
-- END READER single_valued

end

end RicciFlow.Geometry.CigarTwist
