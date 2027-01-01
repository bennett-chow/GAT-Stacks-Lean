/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Distances and curvature on a symmetric steady soliton

We work with the scalar equations along a normal minimizing segment,
a trajectory and a horizontal geodesic. The geometric hypotheses,
Shi's local estimate and the asymptotics of the radius are inputs.
-/

open Set Real

namespace RicciFlow.Geometry.WingLatitude

-- BEGIN READER depth
theorem depth {f v a : ℝ → ℝ} {K H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ t ∈ Icc 0 H, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc 0 H, HasDerivAt v (a t) t)
    (ha : ∀ t ∈ Icc 0 H, a t ∈ Icc 0 K) (he : v H = 0)
    {t : ℝ} (ht : t ∈ Icc 0 H) :
    0 ≤ f 0 - f t ∧ f 0 - f t ≤ K * H ^ 2 / 2 := by
  have hm : ∀ x ∈ Icc 0 H, K * (x - H) ≤ v x ∧ v x ≤ 0 := by
    intro x hx
    rcases hx.2.eq_or_lt with h | h
    · simp [h, he]
    have sub : Icc x H ⊆ Icc 0 H := Icc_subset_Icc hx.1 le_rfl
    have hc : ContinuousOn v (Icc x H) :=
      fun y hy => (hv y (sub hy)).continuousAt.continuousWithinAt
    obtain ⟨y, hy, hr⟩ := exists_hasDerivAt_eq_slope v a h hc
      fun y hy => hv y (sub (Ioo_subset_Icc_self hy))
    rw [eq_div_iff (sub_pos.mpr h).ne', he] at hr
    obtain ⟨h1,h2⟩ := ha y (sub (Ioo_subset_Icc_self hy))
    constructor <;> nlinarith
  have hc : ContinuousOn f (Icc 0 H) :=
    fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have hdec := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 H) hc
    (fun y hy => (hf y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => (hm y (interior_subset hy)).2)
  let g := fun x => f x - K * (x - H) ^ 2 / 2
  have hg : ∀ x ∈ Icc 0 H, HasDerivAt g (v x - K * (x - H)) x := by
    intro x hx
    convert (hf x hx).sub (((((hasDerivAt_id' x).sub_const H).fun_pow 2).const_mul K).div_const 2)
      using 1
    ring
  have hc' : ContinuousOn g (Icc 0 H) :=
    fun y hy => (hg y hy).continuousAt.continuousWithinAt
  have hinc := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 H) hc'
    (fun y hy => (hg y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => sub_nonneg.mpr (hm y (interior_subset hy)).1)
  have h0 := left_mem_Icc.mpr hH
  have hp := hinc h0 ht ht.1
  have hK := (ha 0 h0).1.trans (ha 0 h0).2
  dsimp [g] at hp
  exact ⟨sub_nonneg.mpr (hdec h0 ht ht.1), by nlinarith [mul_nonneg hK (sq_nonneg (t-H))]⟩
-- END READER depth

-- BEGIN READER stretch
theorem stretch {g v : ℝ → ℝ} {K a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (v x) x)
    (hv : ∀ x ∈ Icc a b, v x ≤ 4 * K * g x) :
    g b ≤ exp (4 * K * (b - a)) * g a := by
  let w := fun x => exp (4 * K * (b - x)) * g x
  have hw : ∀ x ∈ Icc a b, HasDerivAt w
      (exp (4 * K * (b - x)) * (v x - 4 * K * g x)) x := by
    intro x hx
    convert (((((hasDerivAt_id' x).const_sub b).const_mul (4 * K)).exp).mul (hg x hx))
      using 1
    ring
  have hc : ContinuousOn w (Icc a b) :=
    fun x hx => (hw x hx).continuousAt.continuousWithinAt
  have hdec := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
    (fun x hx => (hw x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (sub_nonpos.mpr (hv x (interior_subset hx))))
  simpa [w] using hdec (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
-- END READER stretch

-- BEGIN READER mixed
theorem mixed {u w k : ℝ → ℝ} {a L C : ℝ}
    (hL : 0 < L) (ha : a = 4 * L ^ 2)
    (hc : ContinuousOn w (Icc 0 L)) (h0 : w 0 ≤ a) (he : -3 * a ≤ w L)
    (hf : ∀ x ∈ Ioo 0 L, HasDerivAt w (-k x * u x) x)
    (hu : ∀ x ∈ Ioo 0 L, 1 / 2 ≤ u x)
    (hk : ∀ x ∈ Ioo 0 L, 0 ≤ k x)
    (hd : ∀ x ∈ Ioo 0 L, k 0 ≤ k x + C * L) :
    k 0 ≤ (32 + C) * L := by
  obtain ⟨x, hx, hr⟩ := exists_hasDerivAt_eq_slope w (fun y => -k y * u y) hL hc hf
  rw [sub_zero, eq_div_iff hL.ne'] at hr
  have hp : k x * u x ≤ 16 * L := by
    apply le_of_mul_le_mul_right _ hL
    nlinarith
  nlinarith [hd x hx, mul_le_mul_of_nonneg_left (hu x hx) (hk x hx)]
-- END READER mixed

-- BEGIN READER profile
theorem profile {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    2 / (2 * (1 - x ^ 2)) * 4 * (1 - x) ^ 2 / (1/2) =
      8 * (1 - x) / (1 + x) := by
  have hp : 0 < 1 - x ^ 2 := by nlinarith
  field_simp
  ring
-- END READER profile

-- BEGIN READER pole
theorem pole {u R H s d x δ C : ℝ} (hs : 0 < s) (hd : 0 < d) (hδ : 0 < δ)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (h1 : H ≤ x * d)
    (h2 : s * x ^ 2 ≤ δ * u ^ 2) (h3 : R * u ^ 2 ≤ C) :
    R * H ^ 2 ≤ C * δ * d ^ 2 / s := by
  rw [le_div_iff₀ hs]
  calc
    _ ≤ R * (x * d) ^ 2 * s := by gcongr
    _ = R * (s * x ^ 2) * d ^ 2 := by ring
    _ ≤ R * (δ * u ^ 2) * d ^ 2 := by gcongr
    _ = R * u ^ 2 * δ * d ^ 2 := by ring
    _ ≤ _ := by gcongr
-- END READER pole

-- BEGIN READER slice
theorem slice (a : ℝ) :
    (∫ x in -a..a, 1 - x ^ 2) = 2 * a - 2 * a ^ 3 / 3 := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (-a) a :=
    continuous_const.intervalIntegrable _ _
  have hp : IntervalIntegrable (fun x : ℝ => x ^ 2) MeasureTheory.volume (-a) a :=
    (show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hc hp, intervalIntegral.integral_const, integral_pow]
  norm_num
  ring
-- END READER slice

-- BEGIN READER fraction
theorem fraction {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (2 * a - 2 * a ^ 3 / 3) / (4 / 3) - a = a * (1 - a ^ 2) / 2 ∧
      0 ≤ a * (1 - a ^ 2) / 2 := by
  constructor
  · ring
  · exact div_nonneg (mul_nonneg ha.1 (by nlinarith [ha.1, ha.2])) (by norm_num)
-- END READER fraction

end RicciFlow.Geometry.WingLatitude
