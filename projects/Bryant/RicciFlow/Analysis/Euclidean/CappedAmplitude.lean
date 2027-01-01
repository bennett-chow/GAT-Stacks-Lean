/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Uniform square-root heat amplitude estimates from capped potential estimates -/
noncomputable section
namespace RicciFlow.Analysis.Euclidean

/-- A missing finite potential is assigned the cap itself. -/
def potentialCap (m : ℕ) : Option ℝ → ℝ
  | none => m
  | some t => min t (m : ℝ)

/-- The square-root Boltzmann factor, extended by zero at infinite potential. -/
def heatAmplitude : Option ℝ → ℝ
  | none => 0
  | some t => Real.exp (-(t/2))

private theorem amplitude_of_le (u : ℝ) (v : Option ℝ) (hu : 0 ≤ u)
    (hv : ∀ t, v = some t → u ≤ t) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ m : ℕ, 0 < m → dist (potentialCap m (some u)) (potentialCap m v) ≤ m * d) :
    dist (heatAmplitude (some u)) (heatAmplitude v) ≤ 2*d := by
  let m : ℕ := ⌈u⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hlow : u + 1 ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    linarith only [Nat.le_ceil u]
  have hhigh : (m : ℝ) ≤ u + 2 := by
    dsimp [m]
    push_cast
    linarith only [Nat.ceil_lt_add_one hu]
  have hexp : 0 < Real.exp (-(u/2)) := Real.exp_pos _
  have hscale : Real.exp (-(u/2)) * m ≤ 2 := by
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith only [hhigh,Real.add_one_le_exp (u/2)]
  have hcap : u ≤ potentialCap m v := by
    cases v with
    | none => exact (by linarith : u ≤ (m : ℝ))
    | some t => exact le_min (hv t rfl) (by linarith)
  have hdist := h m hm
  rw [Real.dist_eq,show potentialCap m (some u) = u from min_eq_left (by linarith),
    abs_of_nonpos (sub_nonpos.mpr hcap),neg_sub] at hdist
  suffices hb : dist (heatAmplitude (some u)) (heatAmplitude v) ≤
      Real.exp (-(u/2)) * (potentialCap m v - u) from
    hb.trans ((mul_le_mul_of_nonneg_left hdist hexp.le).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hscale hd))
  cases v with
  | none =>
    change dist (Real.exp (-(u/2))) 0 ≤ _ * ((m : ℝ) - u)
    rw [Real.dist_0_eq_abs,abs_of_pos hexp]
    nlinarith only [mul_nonneg hexp.le (show 0 ≤ (m : ℝ) - u - 1 by linarith)]
  | some t =>
    have hut := hv t rfl
    have ht : Real.exp (-(t/2)) ≤ Real.exp (-(u/2)) := Real.exp_le_exp.mpr (by linarith)
    change dist (Real.exp (-(u/2))) (Real.exp (-(t/2))) ≤ _ * (min t (m : ℝ) - u)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht)]
    rcases le_total t (m : ℝ) with htm | hmt
    · rw [min_eq_left htm]
      have hconv := Real.add_one_le_exp (-(t-u)/2)
      have hprod := mul_le_mul_of_nonneg_left hconv hexp.le
      rw [← Real.exp_add,show -(u/2) + -(t-u)/2 = -(t/2) by ring] at hprod
      nlinarith only [hprod,mul_nonneg hexp.le (sub_nonneg.mpr hut)]
    · rw [min_eq_right hmt]
      nlinarith only [mul_nonneg hexp.le (show 0 ≤ (m : ℝ) - u - 1 by linarith),
        (Real.exp_pos (-(t/2))).le]

/-- If each integer truncation satisfies a two-point bound with constant at most
proportional to its cap, the square-root amplitude satisfies one uniform bound. -/
theorem heatAmplitude_dist_of_cap_dist (x y : Option ℝ)
    (hx : ∀ t, x = some t → 0 ≤ t) (hy : ∀ t, y = some t → 0 ≤ t) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ m : ℕ, 0 < m → dist (potentialCap m x) (potentialCap m y) ≤ m * d) :
    dist (heatAmplitude x) (heatAmplitude y) ≤ 2*d := by
  have h' (m : ℕ) (hm : 0 < m) := (dist_comm (potentialCap m x) (potentialCap m y)) ▸ h m hm
  cases x with
  | none =>
    cases y with
    | none => simpa only [dist_self] using (show (0 : ℝ) ≤ 2*d by positivity)
    | some v =>
      rw [dist_comm]
      exact amplitude_of_le v none (hy v rfl) (by simp) hd h'
  | some u =>
    cases y with
    | none => exact amplitude_of_le u none (hx u rfl) (by simp) hd h
    | some v =>
      rcases le_total u v with hle | hge
      · exact amplitude_of_le u (some v) (hx u rfl) (by simpa) hd h
      · rw [dist_comm]
        exact amplitude_of_le v (some u) (hy v rfl) (by simpa) hd h'

end RicciFlow.Analysis.Euclidean
