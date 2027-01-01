/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Distance to a second component and the moving comparison surface

We work with a fixed open set isolating the first piece of the slice.
The heat estimate is for the derivatives at a normalized contact, with the
geometric velocity comparison provided separately. See the book for the
construction of the open set, the smooth cap and its evolution.
-/

open Filter Metric Set
open scoped Topology

namespace RicciFlow.MeanCurvature

-- BEGIN READER separation_radius
theorem separation_radius {E : Type*} [MetricSpace E] {A U : Set E} {p : E} {R : ℝ}
    (hx : p ∈ A ∩ U) (hu : IsOpen U)
    (edge : closure U ∩ (A ∩ ball p R) ⊆ U)
    (piece : ∀ r : ℝ, 0 < r → r < R → IsPreconnected ((A ∩ ball p r) ∩ U))
    (other : (A \ U).Nonempty) (near : infDist p (A \ U) < R) :
    IsGLB {r : ℝ | 0 < r ∧ ¬ IsPreconnected (A ∩ ball p r)} (infDist p (A \ U)) := by
  constructor
  · intro r hr
    by_contra! h
    have eq : (A ∩ ball p r) ∩ U = A ∩ ball p r := by
      refine inter_eq_left.mpr ?_
      intro q hq
      by_contra out
      have hd : infDist p (A \ U) ≤ dist p q := infDist_le_dist_of_mem ⟨hq.1, out⟩
      rw [dist_comm] at hd
      exact (mem_ball.mp hq.2).not_ge (h.le.trans hd)
    exact hr.2 (eq ▸ piece r hr.1 (h.trans near))
  · intro b hb
    by_contra! gt
    obtain ⟨r, hr, hR⟩ := exists_between (lt_min gt near)
    obtain ⟨q, hq, hd⟩ := (infDist_lt_iff other).mp hr
    have pos : 0 < r := dist_nonneg.trans_lt hd
    obtain ⟨small, bound⟩ := lt_min_iff.mp hR
    apply small.not_ge
    apply hb
    refine ⟨pos, fun conn => hq.2 ?_⟩
    apply conn.subset_of_closure_inter_subset hu ⟨p, ⟨hx.1, mem_ball_self pos⟩, hx.2⟩
    · exact fun y hy => edge ⟨hy.1, hy.2.1, ball_subset_ball bound.le hy.2.2⟩
    · exact ⟨hq.1, mem_ball.mpr ((dist_comm q p).trans_lt hd)⟩
-- END READER separation_radius

-- BEGIN READER separation_lipschitz
theorem separation_lipschitz {E : Type*} [MetricSpace E] {B : Set E} (x y : E) :
    |infDist x B - infDist y B| ≤ dist x y := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr infDist_le_infDist_add_dist,
    sub_le_iff_le_add'.mpr (by rw [dist_comm x y]; exact infDist_le_infDist_add_dist)⟩
-- END READER separation_lipschitz

-- BEGIN READER separation_cap
theorem separation_cap (b w q : ℝ) (hb : 0 < b)
    (sphere : w ^ 2 + 2 * b * w + q = 0) :
    w + q / (2 * b) = -(w ^ 2) / (2 * b) ∧ w + q / (2 * b) ≤ 0 := by
  have hp : 0 < 2 * b := mul_pos two_pos hb
  have eq : w + q / (2 * b) = -(w ^ 2) / (2 * b) := by
    rw [eq_div_iff hp.ne', add_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  exact ⟨eq, eq.le.trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) hp.le)⟩
-- END READER separation_cap

-- BEGIN READER separation_speed
theorem separation_speed (h k V g w : ℕ → ℝ) (H v : ℝ)
    (positive : ∀ j, 0 < h j) (below : ∀ j, w j ≤ g j)
    (hit : ∀ j, g j - h j * V j ≤ w j - k j)
    (cap : Tendsto (fun j => k j / h j) atTop (𝓝 H))
    (wall : Tendsto V atTop (𝓝 v)) : H ≤ v := by
  apply le_of_tendsto_of_tendsto cap wall
  exact Eventually.of_forall fun j => (div_le_iff₀ (positive j)).mpr (by
    linarith [below j, hit j])
-- END READER separation_speed

-- BEGIN READER separation_gradient
theorem separation_gradient {d u : ℝ → ℝ} {b p : ℝ}
    (touch : IsLocalMin (fun x => d x - u x ^ 2) 0)
    (unit : u 0 = 1) (hd : HasDerivAt d (-2 * b) 0) (hu : HasDerivAt u p 0) :
    p = -b := by
  have h := touch.hasDerivAt_eq_zero (hd.sub (hu.pow 2))
  norm_num [unit] at h
  linarith
-- END READER separation_gradient

-- BEGIN READER separation_tilt
theorem separation_tilt (b c a : ℝ) (circle : b ^ 2 + c ^ 2 = 1) :
    (1 - b * b + a * c = c ∧ -b * c - a * b = -b) ↔ a = 1 - c := by
  constructor
  · rintro ⟨h, k⟩
    linear_combination c * h - b * k + (1 - a) * circle
  · rintro rfl
    constructor
    · nlinarith
    · ring
-- END READER separation_tilt

-- BEGIN READER separation_rotate
theorem separation_rotate (u : ℝ → ℝ) (θ a : ℝ) (unit : u 0 = 1)
    (hu : HasDerivAt u (-Real.sin θ) 0) (rate : a = 1 - Real.cos θ) :
    HasDerivAt (fun x => x + u x * Real.sin (θ + a * x)) (Real.cos θ) 0 ∧
    HasDerivAt (fun x => u x * Real.cos (θ + a * x)) (-Real.sin θ) 0 := by
  have hs := (separation_tilt _ _ a (Real.sin_sq_add_cos_sq θ)).mpr rate
  have hz := ((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add θ
  have h := (hasDerivAt_id' (0 : ℝ)).add (hu.mul hz.sin)
  have k := hu.mul hz.cos
  simp only [unit, mul_zero, add_zero, mul_one, one_mul] at h k
  constructor
  · convert h using 1
    linarith [hs.1]
  · convert k using 1
    linarith [hs.2]
-- END READER separation_rotate

-- BEGIN READER separation_radial
theorem separation_radial (u : ℝ → ℝ) (a q : ℝ) (hu : Differentiable ℝ u)
    (unit : u 0 = 1) (h : HasDerivAt (deriv u) q 0) :
    HasDerivAt (deriv (fun x => u x * Real.cos (a * x))) (q - a ^ 2) 0 := by
  have hz (x : ℝ) : HasDerivAt (fun t => a * t) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  have formula : deriv (fun x => u x * Real.cos (a * x)) =
      fun x => deriv u x * Real.cos (a * x) + u x * (-Real.sin (a * x) * a) := by
    funext x
    exact ((hu x).hasDerivAt.mul (hz x).cos).deriv
  rw [formula]
  have step := (h.mul (hz 0).cos).add
    ((hu 0).hasDerivAt.mul ((hz 0).sin.neg.mul_const a))
  simp only [Pi.neg_apply, unit, mul_zero, Real.cos_zero, Real.sin_zero, neg_zero, zero_mul,
    add_zero, zero_add, mul_one, one_mul] at step
  convert step using 1
  ring
-- END READER separation_radial



-- BEGIN READER separation_projection
theorem separation_projection (b c du a U F : ℝ) (circle : b ^ 2 + c ^ 2 = 1) :
    b * (b * U + 2 * du * a * c - a ^ 2 * b) +
      c * (F + c * U - 2 * du * a * b - a ^ 2 * c) =
        U + c * F - a ^ 2 := by
  linear_combination (U - a ^ 2) * circle
-- END READER separation_projection

-- BEGIN READER separation_exponential
theorem separation_exponential {v : ℝ → ℝ} {p q : ℝ} (zero : v 0 = 0)
    (hv : HasDerivAt v p 0) (hv' : HasDerivAt (deriv v) q 0) :
    HasDerivAt (fun x => Real.exp (v x) * deriv v x) (q + p ^ 2) 0 := by
  have h := hv.exp.mul hv'
  rw [zero, Real.exp_zero, hv.deriv] at h
  convert h using 1
  ring
-- END READER separation_exponential

-- BEGIN READER separation_heat
theorem separation_heat (b c uT uL fT fL : ℝ)
    (circle : b ^ 2 + c ^ 2 = 1) (angle : 0 ≤ c)
    (flow : fT = fL)
    (barrier : uL + c * fL - (1 - c) ^ 2 ≤ uT + c * fT) :
    0 ≤ 2 * c * (1 - c) ∧ 2 * c * (1 - c) ≤ uT - uL + b ^ 2 := by
  subst fT
  have hc : c ≤ 1 := by nlinarith [sq_nonneg b]
  constructor
  · exact mul_nonneg (mul_nonneg two_pos.le angle) (sub_nonneg.mpr hc)
  · linarith
-- END READER separation_heat

-- BEGIN READER separation_min_test
theorem separation_min_test {E : Type*} {l : Filter E} {x : E}
    {v f g : E → ℝ} (P : Prop)
    (below : ∀ᶠ y in l, v y ≤ min (f y) (g y)) (touch : v x = min (f x) (g x))
    (left : f x ≤ g x → (∀ᶠ y in l, v y ≤ f y) → v x = f x → P)
    (right : g x ≤ f x → (∀ᶠ y in l, v y ≤ g y) → v x = g x → P) : P := by
  rcases le_total (f x) (g x) with h | h
  · exact left h (below.mono fun y hy => hy.trans (min_le_left _ _))
      (touch.trans (min_eq_left h))
  · exact right h (below.mono fun y hy => hy.trans (min_le_right _ _))
      (touch.trans (min_eq_right h))
-- END READER separation_min_test

-- BEGIN READER separation_truncate
theorem separation_truncate (s m A : ℝ) (pos : 0 ≤ m) (positive : 0 ≤ A) (near : m ≤ 2 * s) :
    min m A / 4 ≤ min (s / 2) (min m A) ∧ min (s / 2) (min m A) ≤ min m A := by
  have lower : min m A ≤ m := min_le_left _ _
  exact ⟨le_min (by linarith) (by
    rcases le_total m A with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith), min_le_right _ _⟩
-- END READER separation_truncate

/-- A lower semicontinuous pairing with a bounded loss on short intervals
is continuous from the past. In the application the loss comes from the
one-step heat comparison. -/
-- BEGIN READER separation_past
theorem separation_past (F G : ℝ → ℝ) (a t C M δ : ℝ) (pos : 0 < δ)
    (lower : LowerSemicontinuousWithinAt F (Icc a t) t)
    (bound : ∀ s ∈ Icc a t, G s ≤ M)
    (step : ∀ s ∈ Icc a t, t - s ≤ δ →
      F s - (t - s) * G s - C * (t - s) ^ 2 ≤ F t) :
    ContinuousWithinAt F (Icc a t) t := by
  let L := 𝓝[Icc a t] t
  have approach : Tendsto (fun s : ℝ => t - s) L (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := t)).sub
      (show Tendsto (fun s : ℝ => s) L (𝓝 t) from nhdsWithin_le_nhds)
  have upper : Tendsto (fun s => F t + (t - s) * M + C * (t - s) ^ 2) L (𝓝 (F t)) := by
    simpa using ((tendsto_const_nhds (x := F t)).add (approach.mul_const M)).add
      ((approach.pow 2).const_mul C)
  refine tendsto_order.2 ⟨lower, fun b hb => ?_⟩
  filter_upwards [self_mem_nhdsWithin, approach.eventually (gt_mem_nhds pos),
    upper.eventually (gt_mem_nhds hb)] with s hs hδ hupper
  exact lt_of_le_of_lt (by
    linarith [step s hs (le_of_lt hδ), mul_le_mul_of_nonneg_left (bound s hs)
      (sub_nonneg.mpr hs.2)]) hupper
-- END READER separation_past

-- BEGIN READER separation_steps
theorem separation_steps (n : ℕ) (F G : ℕ → ℝ) (h C : ℝ)
    (step : ∀ i < n, F (i + 1) ≥ F i - h * G i - C * h ^ 2) :
    -(∑ i ∈ Finset.range n, h * G i) - n * (C * h ^ 2) ≤ F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih fun i hi => step i (Nat.lt_succ_of_lt hi)
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [step n (Nat.lt_succ_self n)]
-- END READER separation_steps

open MeasureTheory

-- BEGIN READER separation_average
theorem separation_average (F G : ℝ → ℝ) (a b C h : ℝ)
    (pos : 0 ≤ h) (room : a + h ≤ b)
    (hf : IntervalIntegrable F volume a b)
    (hg : IntervalIntegrable G volume a b)
    (step : ∀ t ∈ Icc a (b - h), -h * G t - C * h ^ 2 ≤ F (t + h) - F t) :
    -h * (∫ t in a..b-h, G t) - (b - h - a) * (C * h ^ 2) ≤
    (∫ t in b-h..b, F t) - ∫ t in a..a+h, F t := by
  have ab : a ≤ b := by linarith
  have lo : a ≤ b - h := by linarith
  have hi : b - h ≤ b := by linarith
  have end₁ : a ≤ a + h := by linarith
  have seg {x y : ℝ} (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) :
      uIcc x y ⊆ uIcc a b := by
    rw [uIcc_of_le ab, uIcc_of_le xy]
    exact Icc_subset_Icc ax yb
  have f₁ := hf.mono_set (seg le_rfl lo hi)
  have f₂ := hf.mono_set (seg end₁ room le_rfl)
  have g₁ := hg.mono_set (seg le_rfl lo hi)
  have shift : IntervalIntegrable (fun t => F (t + h)) volume a (b - h) := by
    simpa only [add_sub_cancel_right] using f₂.comp_add_right h
  have z := intervalIntegral.integral_mono_on lo
    ((g₁.const_mul (-h)).sub (intervalIntegrable_const (c := C * h ^ 2)))
    (shift.sub f₁) step
  rw [intervalIntegral.integral_sub (g₁.const_mul (-h)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_sub shift f₁, intervalIntegral.integral_comp_add_right,
    sub_add_cancel] at z
  linarith only [z, intervalIntegral.integral_add_adjacent_intervals f₁
    (hf.mono_set (seg lo hi le_rfl)), intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (seg le_rfl end₁ room)) f₂]
-- END READER separation_average

-- BEGIN READER separation_from_steps
theorem separation_from_steps (F G : ℝ → ℝ) (a b C M δ : ℝ)
    (ab : a < b) (hc : 0 ≤ C) (hm : 0 ≤ M) (hd : 0 < δ)
    (hf : IntervalIntegrable F volume a b)
    (hg : IntervalIntegrable G volume a b)
    (bound : ∀ t ∈ Icc a b, |G t| ≤ M)
    (step : ∀ t h, a ≤ t → 0 ≤ h → h ≤ δ → t + h ≤ b →
      -h * G t - C * h ^ 2 ≤ F (t + h) - F t) :
    -(∫ t in a..b, G t) ≤ F b - F a := by
  have inc (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b)
      (hxy : x ≤ y) (h : y - x ≤ δ) (h1 : y - x ≤ 1) :
      -(M + C) * (y - x) ≤ F y - F x := by
    have s := step x (y - x) hx (sub_nonneg.mpr hxy) h (by linarith)
    rw [add_sub_cancel] at s
    have small : (y - x) ^ 2 ≤ y - x := by nlinarith
    linarith only [s, mul_le_mul_of_nonneg_left small hc, mul_le_mul_of_nonneg_left
      (abs_le.mp (bound x ⟨hx, hxy.trans hy⟩)).2 (sub_nonneg.mpr hxy)]
  let K := C * (b - a) + 2 * (M + C) + M
  have est : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      -(∫ t in a..b, G t) ≤ F b - F a + K * h := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ab)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with h ph dh rh sh
    change 0 < h at ph
    change h < δ at dh
    change h < b - a at rh
    change h < 1 at sh
    have lo : a ≤ b - h := by linarith
    have hi : b - h ≤ b := by linarith
    have end₁ : a ≤ a + h := by linarith
    have seg {x y : ℝ} (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) :
        uIcc x y ⊆ uIcc a b := by
      rw [uIcc_of_le ab.le, uIcc_of_le xy]
      exact Icc_subset_Icc ax yb
    have av := separation_average F G a b C h ph.le (by linarith) hf hg
      (fun t ht => step t h ht.1 ph.le dh.le (by linarith [ht.2]))
    have left : (∫ _ in a..a+h, F a - (M + C) * h) ≤ ∫ t in a..a+h, F t := by
      apply intervalIntegral.integral_mono_on end₁ intervalIntegrable_const
        (hf.mono_set (seg le_rfl end₁ (by linarith)))
      intro t ht
      linarith only [inc a t le_rfl (by linarith [ht.2]) ht.1 (by linarith [ht.2])
        (by linarith [ht.2]), mul_le_mul_of_nonneg_left ht.2 (add_nonneg hm hc)]
    have right : (∫ t in b-h..b, F t) ≤ ∫ _ in b-h..b, F b + (M + C) * h := by
      apply intervalIntegral.integral_mono_on hi (hf.mono_set (seg lo hi le_rfl))
        intervalIntegrable_const
      intro t ht
      linarith only [inc t b (lo.trans ht.1) le_rfl ht.2 (by linarith [ht.1])
        (by linarith [ht.1]), mul_le_mul_of_nonneg_left ht.1 (add_nonneg hm hc)]
    have g₂ := hg.mono_set (seg lo hi le_rfl)
    have tail : (∫ _ in b-h..b, -M) ≤ ∫ t in b-h..b, G t :=
      intervalIntegral.integral_mono_on hi intervalIntegrable_const g₂
        (fun t ht => (abs_le.mp (bound t ⟨lo.trans ht.1, ht.2⟩)).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at left right tail
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (seg le_rfl lo hi)) g₂]
    apply le_of_mul_le_mul_left _ ph
    dsimp [K]
    linarith only [av, left, right, mul_le_mul_of_nonneg_left tail ph.le,
      mul_nonneg hc (pow_nonneg ph.le 3)]
  have lim : Tendsto (fun h : ℝ => F b - F a + K * h) (𝓝[>] 0) (𝓝 (F b - F a)) := by
    have idlim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using (idlim.const_mul K).const_add (F b - F a)
  exact ge_of_tendsto lim est
-- END READER separation_from_steps

-- BEGIN READER separation_flatten
theorem separation_flatten (χ : ℝ → ℝ) (L x : ℝ) (hp : 0 < L)
    (smooth : DifferentiableAt ℝ χ (-x / L))
    (bounded : |χ (-x / L)| ≤ 1)
    (slope : |deriv χ (-x / L)| ≤ 2)
    (support : deriv χ (-x / L) ≠ 0 → |x| ≤ 2 * L) :
    |deriv (fun t => t * χ (-t / L)) x| ≤ 5 := by
  have hr : HasDerivAt (fun t : ℝ => -t / L) (-1 / L) x := ((hasDerivAt_id' x).neg.div_const L)
  have chain := smooth.hasDerivAt.comp x hr
  have prod := ((hasDerivAt_id' x).mul chain).deriv
  change |deriv ((fun y : ℝ => y) * (χ ∘ fun y => -y / L)) x| ≤ 5
  rw [prod]
  simp only [Function.comp_apply, one_mul]
  apply (abs_add_le _ _).trans
  suffices h : |x * (deriv χ (-x / L) * (-1 / L))| ≤ 4 by linarith
  by_cases hz : deriv χ (-x / L) = 0
  · simp [hz]
  rw [abs_mul, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hp, ← mul_assoc,
    mul_one_div, div_le_iff₀ hp]
  nlinarith [mul_le_mul (support hz) slope (abs_nonneg (deriv χ (-x / L)))
    (by positivity : 0 ≤ 2 * L)]
-- END READER separation_flatten

-- BEGIN READER separation_combine
theorem separation_combine (u v η ρ ηt vt a b c : ℝ) :
    (-ηt * u * ρ + a * ρ - u * b) +
      (ηt * v * ρ + η * vt * ρ + η * c + v * b) =
    -(u - v) * (ηt * ρ + b) + ρ * a + η * (vt * ρ + c) := by
  ring
-- END READER separation_combine

end RicciFlow.MeanCurvature
