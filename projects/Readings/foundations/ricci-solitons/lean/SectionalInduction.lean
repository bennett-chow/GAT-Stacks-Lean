/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Increasing the weight of the least plane

All eigenvalues here are in sectional curvature units. At contact, use the
drift Laplacian of a smooth upper support for the least eigenvalue. The final
argument needs the existence of cutoff contacts with arbitrarily small error,
but no continuity of the chosen eigenframes.
-/

namespace RicciFlow.Geometry.SectionalInduction

/-- Half the scalar curvature. -/
def half (a b c : ℝ) : ℝ := a + b + c

/-- Half squared norm of Ricci in the same units. -/
def reaction (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2 + a * b + b * c + c * a

/-- Add k times the least plane to half the scalar curvature. -/
def weight (k a b c : ℝ) : ℝ := half a b c + k * a

/-- Drift Laplacian on the chosen upper support. -/
def drift (μ k a b c : ℝ) : ℝ :=
  2 * μ * weight k a b c - 2 * (reaction a b c + k * (a ^ 2 + b * c))

-- BEGIN READER support_equation
theorem support_equation (a b c μ dS dRic : ℝ)
    (hs : dS = 2 * μ * half a b c - ((b + c) ^ 2 + (c + a) ^ 2 + (a + b) ^ 2))
    (hr : dRic = 2 * μ * (b + c) - 2 * (c * (c + a) + b * (a + b))) :
    dS - dRic = 2 * μ * a - 2 * (a ^ 2 + b * c) ∧
    ∀ k, dS + k * (dS - dRic) = drift μ k a b c := by
  rw [hs, hr]
  unfold drift weight half reaction
  constructor
  · ring
  · intro k
    ring
-- END READER support_equation

-- BEGIN READER factor
theorem factor (k a b c : ℝ) :
    reaction a b c + k * (a ^ 2 + b * c) =
      2 * a ^ 2 + (k - 1) * (b - a) * (c - a) + (b + c) * weight (k - 1) a b c := by
  unfold reaction weight half
  ring
-- END READER factor

-- BEGIN READER gain
theorem gain {μ k a b c : ℝ} (hμ : 0 ≤ μ) (hk : 1 ≤ k) (hab : a ≤ b) (hac : a ≤ c)
    (hp : 0 ≤ weight (k - 1) a b c) (hw : weight k a b c < 0) :
    drift μ k a b c ≤ -4 * (weight k a b c) ^ 2 := by
  have hw' : weight k a b c = weight (k - 1) a b c + a := by unfold weight; ring
  have ha : a < 0 := by linarith
  have hbc : 0 ≤ b + c := by
    unfold weight half at hp
    nlinarith
  have ht := mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hab))
    (sub_nonneg.mpr hac)
  have hd : weight k a b c ^ 2 ≤ a ^ 2 := by
    nlinarith [mul_nonneg hp (show 0 ≤ -a - weight k a b c by linarith)]
  unfold drift
  rw [factor]
  linarith [mul_nonneg hbc hp, mul_nonpos_of_nonneg_of_nonpos hμ hw.le]
-- END READER gain

/-- At a negative minimum of h²W write e = h Lh - 3|∇h|². The hypothesis is
the cutoff contact test at arbitrarily small lower error. The inequality
against the old value uses a cutoff equal to one at x. -/
def Contacts {M : Type*} (a b c : M → ℝ) (μ : ℝ) : Prop :=
  ∀ (k : ℕ) (x : M), weight (k + 1) (a x) (b x) (c x) < 0 →
    ∀ ε : ℝ, 0 < ε → ∃ (y : M) (h e : ℝ),
      h ^ 2 * weight (k + 1) (a y) (b y) (c y) ≤ weight (k + 1) (a x) (b x) (c x) ∧
      -ε ≤ e ∧
      0 ≤ h ^ 2 * drift μ (k + 1) (a y) (b y) (c y) +
        2 * weight (k + 1) (a y) (b y) (c y) * e

-- BEGIN READER contact_bound
theorem contact_bound {w h e ε d : ℝ} (hw : w < 0) (hd : d ≤ -4 * w ^ 2) (he : -ε ≤ e)
    (hc : 0 ≤ h ^ 2 * d + 2 * w * e) : -ε / 2 ≤ h ^ 2 * w := by
  have h₁ := mul_le_mul_of_nonneg_left hd (sq_nonneg h)
  have h₂ := mul_le_mul_of_nonpos_left he hw.le
  by_contra! hbad
  have h₃ := mul_lt_mul_of_neg_left hbad hw
  linarith
-- END READER contact_bound

variable {M : Type*} {a b c : M → ℝ} {μ : ℝ}

-- BEGIN READER successive_weights
theorem successive_weights (hμ : 0 ≤ μ) (hab : ∀ x, a x ≤ b x) (hac : ∀ x, a x ≤ c x)
    (hS : ∀ x, 0 ≤ half (a x) (b x) (c x)) (hc : Contacts a b c μ) :
    ∀ (k : ℕ) (x : M), 0 ≤ weight k (a x) (b x) (c x) := by
  intro k
  induction k with
  | zero => intro x; simpa [weight] using hS x
  | succ k ih =>
    intro x
    rw [Nat.cast_succ]
    by_contra! hbad
    obtain ⟨y, h, e, hm, he, ht⟩ := hc k x hbad _ (neg_pos.mpr hbad)
    have hw : weight (k + 1) (a y) (b y) (c y) < 0 := by
      by_contra! hw
      exact (not_le.mpr (hm.trans_lt hbad)) (mul_nonneg (sq_nonneg h) hw)
    have hp : 0 ≤ weight (↑k + 1 - 1) (a y) (b y) (c y) := by simpa using ih y
    have hd := gain hμ (le_add_of_nonneg_left (Nat.cast_nonneg k)) (hab y) (hac y) hp hw
    linarith [contact_bound hw hd he ht]
-- END READER successive_weights

-- BEGIN READER no_negative_plane
theorem no_negative_plane (hμ : 0 ≤ μ) (hab : ∀ x, a x ≤ b x) (hac : ∀ x, a x ≤ c x)
    (hS : ∀ x, 0 ≤ half (a x) (b x) (c x)) (hc : Contacts a b c μ) (x : M) :
    0 ≤ a x := by
  by_contra! hbad
  obtain ⟨k, hk⟩ := exists_nat_gt (half (a x) (b x) (c x) / -a x)
  have h := successive_weights hμ hab hac hS hc k x
  unfold weight at h
  linarith [(div_lt_iff₀ (neg_pos.mpr hbad)).mp hk]
-- END READER no_negative_plane

-- BEGIN READER second_zero
theorem second_zero {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c)
    (hmin : 0 ≤ 2 * μ * 0 - 2 * ((0 : ℝ) ^ 2 + b * c)) : b = 0 := by
  nlinarith
-- END READER second_zero

end RicciFlow.Geometry.SectionalInduction
