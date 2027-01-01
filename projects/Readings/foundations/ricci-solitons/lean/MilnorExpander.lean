/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Unimodular three-dimensional brackets in the expanding equation

In a Milnor frame the three cyclic brackets are multiples p, q and r of
the remaining vectors. Check the Koszul identity, the Ricci contraction,
the component equations forced by a derivation and the resulting list.
The reduction to such a frame and a derivation is geometric input.
-/

noncomputable section

open Matrix

namespace RicciFlow.Geometry.MilnorExpander

abbrev Space := Fin 3 → ℝ

def axis : Fin 3 → Space := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

def bracket (p q r : ℝ) (u v : Space) : Space :=
  ![p * (u 1 * v 2 - u 2 * v 1), q * (u 2 * v 0 - u 0 * v 2),
    r * (u 0 * v 1 - u 1 * v 0)]

def mu (p q r : ℝ) := (q + r - p) / 2

def connection (p q r : ℝ) (u v : Space) : Space :=
  ![mu q r p * u 1 * v 2 - mu r p q * u 2 * v 1,
    mu r p q * u 2 * v 0 - mu p q r * u 0 * v 2,
    mu p q r * u 0 * v 1 - mu q r p * u 1 * v 0]

-- BEGIN READER koszul
theorem koszul (p q r : ℝ) (u v w : Space) :
    2 * (connection p q r u v ⬝ᵥ w) =
      bracket p q r u v ⬝ᵥ w - bracket p q r v w ⬝ᵥ u + bracket p q r w u ⬝ᵥ v := by
  simp [connection, mu, bracket, dotProduct, Fin.sum_univ_succ]
  ring
-- END READER koszul

def curvature (p q r : ℝ) (u v w : Space) : Space :=
  connection p q r u (connection p q r v w) -
    connection p q r v (connection p q r u w) - connection p q r (bracket p q r u v) w

def ricci (p q r : ℝ) (u v : Space) : ℝ :=
  ∑ i : Fin 3, curvature p q r (axis i) u v i

def entry (p q r : ℝ) := (p ^ 2 - (q - r) ^ 2) / 2

-- BEGIN READER contraction
theorem contraction (p q r : ℝ) (u v : Space) :
    ricci p q r u v = entry p q r * u 0 * v 0 + entry q r p * u 1 * v 1 +
      entry r p q * u 2 * v 2 := by
  simp [ricci, curvature, connection, mu, bracket, axis, Fin.sum_univ_succ, entry]
  ring
-- END READER contraction

def Derives (p q r : ℝ) (D : Space →ₗ[ℝ] Space) : Prop :=
  ∀ u v, D (bracket p q r u v) = bracket p q r (D u) v + bracket p q r u (D v)

def Solves (p q r : ℝ) (D : Space →ₗ[ℝ] Space) : Prop :=
  ∀ u v, (D u ⬝ᵥ v + u ⬝ᵥ D v) / 2 = ricci p q r u v + (u ⬝ᵥ v) / 2

def rate (p q r : ℝ) := entry p q r + 1 / 2

def Law (p q r : ℝ) : Prop :=
  p ≠ 0 → rate p q r = rate q r p + rate r p q

variable {p q r : ℝ} {D : Space →ₗ[ℝ] Space}

-- BEGIN READER diagonal
theorem diagonal (h : Solves p q r D) :
    D (axis 0) 0 = rate p q r ∧ D (axis 1) 1 = rate q r p ∧ D (axis 2) 2 = rate r p q := by
  have h₀ := h (axis 0) (axis 0)
  have h₁ := h (axis 1) (axis 1)
  have h₂ := h (axis 2) (axis 2)
  simp only [dotProduct, axis, Fin.isValue, cons_val_zero, cons_val', cons_val_fin_one,
    Fin.sum_univ_succ, mul_one, cons_val_succ, Fin.succ_zero_eq_one, mul_zero,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_const_zero, add_zero, one_mul,
    zero_mul, add_self_div_two, contraction, cons_val_one, cons_val, one_div, zero_add,
    Finset.sum_singleton, Fin.succ_one_eq_two, Finset.sum_const, Finset.card_singleton,
    one_smul, rate] at h₀ h₁ h₂ ⊢
  exact ⟨by linarith, by linarith, by linarith⟩
-- END READER diagonal

-- BEGIN READER derivation
theorem derivation (h : Solves p q r D) (hd : Derives p q r D) :
    Law p q r ∧ Law q r p ∧ Law r p q := by
  have h₀ : bracket p q r (axis 1) (axis 2) = p • axis 0 := by
    ext i
    fin_cases i <;> simp [axis, bracket]
  have h₁ : bracket p q r (axis 2) (axis 0) = q • axis 1 := by
    ext i
    fin_cases i <;> simp [axis, bracket]
  have h₂ : bracket p q r (axis 0) (axis 1) = r • axis 2 := by
    ext i
    fin_cases i <;> simp [axis, bracket]
  have e₀ := congrFun (hd (axis 1) (axis 2)) 0
  have e₁ := congrFun (hd (axis 2) (axis 0)) 1
  have e₂ := congrFun (hd (axis 0) (axis 1)) 2
  rw [h₀, map_smul] at e₀
  rw [h₁, map_smul] at e₁
  rw [h₂, map_smul] at e₂
  obtain ⟨d₀, d₁, d₂⟩ := diagonal h
  simp only [axis, Fin.isValue, cons_val_zero, Pi.smul_apply, smul_eq_mul, bracket,
    cons_val_one, cons_val', cons_val, cons_val_fin_one, mul_one, mul_zero, sub_zero,
    zero_sub, mul_neg, sub_self, one_mul, zero_mul, Pi.add_apply] at e₀ e₁ e₂ d₀ d₁ d₂
  constructor
  · intro hp
    rw [← d₀, ← d₁, ← d₂]
    apply mul_left_cancel₀ hp
    linarith
  constructor
  · intro hq
    rw [← d₁, ← d₂, ← d₀]
    apply mul_left_cancel₀ hq
    linarith
  · intro hr
    rw [← d₂, ← d₀, ← d₁]
    apply mul_left_cancel₀ hr
    linarith
-- END READER derivation

-- BEGIN READER one_axis
theorem one_axis (hp : p ≠ 0) (h : Law p 0 0) : p ^ 2 = 1 / 3 := by
  have hh := h hp
  unfold rate entry at hh
  linarith
-- END READER one_axis

-- BEGIN READER two_axes
theorem two_axes (hp : p ≠ 0) (hq : q ≠ 0) (h : Law p q 0) (k : Law q 0 p) :
    p ^ 2 = 1 / 4 ∧ q = -p := by
  have ha := h hp
  have hb := k hq
  unfold rate entry at ha hb
  have he : p ^ 2 = q ^ 2 := by linarith
  have hn : p - q ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh] at ha hb
    linarith
  have hz : p + q = 0 := (mul_eq_zero.mp
    (show (p - q) * (p + q) = 0 by linarith)).resolve_left hn
  have hq' : q = -p := by linarith
  rw [hq'] at ha hb
  exact ⟨by linarith, hq'⟩
-- END READER two_axes

-- BEGIN READER three_axes
theorem three_axes (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (h : Law p q r) (k : Law q r p) (l : Law r p q) : False := by
  have h₁ := h hp
  have h₂ := k hq
  have h₃ := l hr
  unfold rate entry at h₁ h₂ h₃
  have ha : mu q r p * mu r p q = -1 / 4 := by unfold mu; linarith
  have hb : mu p q r * mu r p q = -1 / 4 := by unfold mu; linarith
  have hc : mu p q r * mu q r p = -1 / 4 := by unfold mu; linarith
  have hn : mu r p q ≠ 0 := right_ne_zero_of_mul
    (show mu q r p * mu r p q ≠ 0 by linarith)
  rw [mul_right_cancel₀ hn (hb.trans ha.symm)] at hc
  linarith [sq_nonneg (mu q r p)]
-- END READER three_axes

/-- In this order the possibilities are flat, Nil, Sol. -/
def Model (p q r : ℝ) : Prop :=
  (p = 0 ∧ q = 0 ∧ r = 0) ∨
  (p ^ 2 = 1 / 3 ∧ q = 0 ∧ r = 0) ∨
  (p ^ 2 = 1 / 4 ∧ q = -p ∧ r = 0)

private theorem classify_zero (h : Law p q 0) (k : Law q 0 p) : Model p q 0 ∨ Model q 0 p := by
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · exact Or.inl (Or.inl ⟨rfl, hq, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨one_axis hq k, rfl, rfl⟩))
  · by_cases hq : q = 0
    · subst q
      exact Or.inl (Or.inr (Or.inl ⟨one_axis hp h, rfl, rfl⟩))
    · obtain ⟨ha, hb⟩ := two_axes hp hq h k
      exact Or.inl (Or.inr (Or.inr ⟨ha, hb, rfl⟩))

-- BEGIN READER classification
theorem classification (h : Solves p q r D) (hd : Derives p q r D) :
    Model p q r ∨ Model q r p ∨ Model r p q := by
  obtain ⟨a, b, c⟩ := derivation h hd
  by_cases hp : p = 0
  · subst p
    exact Or.inr (classify_zero b c)
  by_cases hq : q = 0
  · subst q
    rcases classify_zero c a with hc | ha
    · exact Or.inr (Or.inr hc)
    · exact Or.inl ha
  by_cases hr : r = 0
  · subst r
    exact (classify_zero a b).imp id Or.inl
  exact (three_axes hp hq hr a b c).elim
-- END READER classification

end RicciFlow.Geometry.MilnorExpander
