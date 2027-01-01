/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Circle size, volume and the ray case

Real variable estimates used in a proof of Lai's ray theorem. In the
applications the two successive derivative bounds apply to the rotational
Jacobi field, and the logarithmic estimate applies to the product of the
orbit radius with the speed of the soliton field. The geometric inputs
and classification are separate.
-/

open Set Real

namespace RicciFlow.Geometry.WingBall

-- BEGIN READER growth
theorem growth {f g : ℝ → ℝ} {a c : ℝ} (ha : 0 ≤ a)
    (hd : ∀ t ∈ Icc 0 a, HasDerivAt f (g t) t)
    (hl : ∀ t ∈ Icc 0 a, c ≤ g t) :
    c * a ≤ f a - f 0 := by
  have hc : ContinuousOn f (Icc 0 a) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hg (x : ℝ) (hx : x ∈ interior (Icc 0 a)) := hd x (interior_subset hx)
  have h := (convex_Icc (0 : ℝ) a).mul_sub_le_image_sub_of_le_deriv hc
    (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hg x hx).deriv.symm ▸ hl x (interior_subset hx))
    0 (left_mem_Icc.mpr ha) a (right_mem_Icc.mpr ha) ha
  simpa only [sub_zero] using h
-- END READER growth

-- BEGIN READER normal
theorem normal {J v K : ℝ → ℝ} {a r : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (ht : a ≤ r / 4) (hj : J 0 = 0) (hv : v 0 = 1)
    (hJ : ∀ s ∈ Icc 0 a, HasDerivAt J (v s) s)
    (hV : ∀ s ∈ Icc 0 a, HasDerivAt v (-(K s * J s)) s)
    (hK : ∀ s ∈ Icc 0 a, 0 ≤ K s ∧ K s ≤ 1 / r ^ 2)
    (hpos : ∀ s ∈ Icc 0 a, 0 ≤ J s) :
    15 / 16 * a ≤ J a := by
  have gap (x : ℝ) (hx : x ∈ Icc 0 a) : Icc 0 x ⊆ Icc 0 a := Icc_subset_Icc_right hx.2
  have hupper (x : ℝ) (hx : x ∈ Icc 0 a) : v x ≤ 1 := by
    have hh := growth (f := fun s => -v s) (g := fun s => -(-(K s * J s))) (c := 0)
      hx.1 (fun s hs => (hV s (gap x hx hs)).neg)
      (fun s hs => neg_nonneg.mpr (neg_nonpos.mpr
        (mul_nonneg (hK s (gap x hx hs)).1 (hpos s (gap x hx hs)))))
    simp only [hv] at hh
    linarith
  have hline (x : ℝ) (hx : x ∈ Icc 0 a) : J x ≤ x := by
    have hh := growth (f := fun s => -J s) (g := fun s => -v s) (c := -1)
      hx.1 (fun s hs => (hJ s (gap x hx hs)).neg)
      (fun s hs => neg_le_neg (hupper s (gap x hx hs)))
    simp only [hj] at hh
    linarith
  have hfall (s : ℝ) (hs : s ∈ Icc 0 a) : -(1 / (4 * r)) ≤ -(K s * J s) := by
    apply neg_le_neg
    calc
      _ ≤ 1 / r ^ 2 * (r / 4) := mul_le_mul (hK s hs).2
        ((hline s hs).trans (hs.2.trans ht)) (hpos s hs) (by positivity)
      _ = _ := by field_simp
  have hlow (x : ℝ) (hx : x ∈ Icc 0 a) : 15 / 16 ≤ v x := by
    have hh := growth (g := fun s => -(K s * J s)) hx.1
      (fun s hs => hV s (gap x hx hs)) (fun s hs => hfall s (gap x hx hs))
    have hsmall : 1 / (4 * r) * x ≤ 1 / 16 := by
      field_simp
      linarith [hx.2]
    rw [hv] at hh
    linarith
  simpa only [hj, sub_zero] using growth ha hJ hlow
-- END READER normal

-- BEGIN READER patch
theorem patch {r H u b z : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hz : 0 < z) (he : z ≤ r) (hw : b * z ≤ 1)
    (hH : 3 * r / 32 ≤ H) (hrec : 1 / u ≤ b + 64 / H) :
    z / 1024 ≤ u := by
  have hp : 0 < H := by linarith
  have hq : (64 / H) * z ≤ 1023 := by
    field_simp
    linarith
  have hc : 1 / u * z ≤ 1024 := by
    linarith only [mul_le_mul_of_nonneg_right hrec hz.le, hq, hw]
  field_simp at hc ⊢
  linarith
-- END READER patch

-- BEGIN READER trace
theorem trace {A B C R : ℝ} (hA : 0 ≤ A) (hR : R = 2 * (A + B + C)) :
    R / 2 ≤ (A + B) + (A + C) := by
  linarith
-- END READER trace

-- BEGIN READER trajectory
theorem trajectory {P R D : ℝ → ℝ} {t h : ℝ}
    (ht : 0 ≤ t) (hp : ∀ s ∈ Icc 0 t, 0 < P s)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt P (D s * P s) s)
    (hRic : ∀ s ∈ Icc 0 t, R s / 2 ≤ D s)
    (hmon : ∀ s ∈ Icc 0 t, R t ≤ R s) (hu : P t ≤ h + t) :
    R t / 2 * t ≤ log (h + t) - log (P 0) := by
  have hlog (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun x => log (P x)) (D s) s := by
    have h := (hd s hs).log (hp s hs).ne'
    rwa [mul_div_cancel_right₀ _ (hp s hs).ne'] at h
  have hlo (s : ℝ) (hs : s ∈ Icc 0 t) : R t / 2 ≤ D s :=
    le_trans (by linarith [hmon s hs] : R t / 2 ≤ R s / 2) (hRic s hs)
  apply (growth ht hlog hlo).trans
  exact sub_le_sub (Real.log_le_log
    (hp t (right_mem_Icc.mpr ht)) hu) le_rfl
-- END READER trajectory

end RicciFlow.Geometry.WingBall
