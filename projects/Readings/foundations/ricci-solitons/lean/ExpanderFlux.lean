/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The last unit of a radial segment on an expanding Ricci soliton

In dimension m + 2 write the polar density as J = w^(m+1). Before the cut,
w'' ≤ -ρ w/(m+1) where ρ is Ricci in the radial direction. Nonnegative Ricci
gives 0 ≤ ρ ≤ R. Pass from the boundary value of J to its value under the
radial integral with leading coefficient exactly one.

The geometric inputs are stated in Ray. The proof uses real functions on a
single segment. Angular integration, the soliton flux identity and the
measure-zero assertion about cut points are separate geometric arguments.
-/

open Set MeasureTheory

namespace RicciFlow.Geometry.ExpanderFlux

/-- The radius r is strictly before the cut. Extend w smoothly through 0. -/
structure Ray (m : ℕ) (r : ℝ) (w v z ρ R : ℝ → ℝ) : Prop where
  length : 2 ≤ r
  zero : w 0 = 0
  nonneg : ∀ s ∈ Icc 0 r, 0 ≤ w s
  first : ∀ s ∈ Icc 0 r, HasDerivAt w (v s) s
  second : ∀ s ∈ Icc 0 r, HasDerivAt v (z s) s
  cont : ContinuousOn z (Icc 0 r)
  radial : ContinuousOn ρ (Icc 0 r)
  scalar : ContinuousOn R (Icc 0 r)
  bounds : ∀ s ∈ Icc 0 r, 0 ≤ ρ s ∧ ρ s ≤ R s
  jacobi : ∀ s ∈ Icc 0 r, ρ s * w s ≤ (m + 1 : ℝ) * -z s

variable {m : ℕ} {r : ℝ} {w v z ρ R : ℝ → ℝ}

private theorem Ray.concave (h : Ray m r w v z ρ R) {s : ℝ} (hs : s ∈ Icc 0 r) :
    z s ≤ 0 := by
  have h₁ := (mul_nonneg (h.bounds s hs).1 (h.nonneg s hs)).trans (h.jacobi s hs)
  have h₂ : 0 < (m + 1 : ℝ) := by positivity
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_right h₁ h₂)

private theorem Ray.falling (h : Ray m r w v z ρ R) : AntitoneOn v (Icc 0 r) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := z) (convex_Icc _ _)
  · exact fun t ht => (h.second t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (h.second t (interior_subset ht)).hasDerivWithinAt
  · exact fun _ ht => h.concave (interior_subset ht)

-- BEGIN READER tangent
theorem tangent (h : Ray m r w v z ρ R) {s : ℝ} (hs : 0 < s) (hr : s ≤ r) :
    s * v s ≤ w s := by
  have hw : ContinuousOn w (Icc 0 s) :=
    fun t ht => (h.first t ⟨ht.1, ht.2.trans hr⟩).continuousAt.continuousWithinAt
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope w v hs hw
    (fun t ht => h.first t ⟨ht.1.le, ht.2.le.trans hr⟩)
  rw [h.zero, sub_zero, sub_zero] at he
  have hv := h.falling (show u ∈ Icc 0 r from ⟨hu.1.le, hu.2.le.trans hr⟩)
    ⟨hs.le, hr⟩ hu.2.le
  rw [he] at hv
  simpa only [mul_comm] using (le_div_iff₀ hs).mp hv
-- END READER tangent

-- BEGIN READER ratio
theorem ratio (h : Ray m r w v z ρ R) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ r) :
    w t ≤ t / s * w s := by
  rcases hst.eq_or_lt with he | he
  · subst t
    rw [div_self hs.ne', one_mul]
  have hw : ContinuousOn w (Icc s t) := fun u hu =>
    (h.first u ⟨hs.le.trans hu.1, hu.2.trans ht⟩).continuousAt.continuousWithinAt
  obtain ⟨u, hu, hk⟩ := exists_hasDerivAt_eq_slope w v he hw
    (fun u hu => h.first u ⟨hs.le.trans hu.1.le, hu.2.le.trans ht⟩)
  have hv := h.falling (show s ∈ Icc 0 r from ⟨hs.le, hst.trans ht⟩)
    ⟨hs.le.trans hu.1.le, hu.2.le.trans ht⟩ hu.1.le
  have hb := tangent h hs (hst.trans ht)
  have hl := (div_le_iff₀ (sub_pos.mpr he)).mp (hk.symm.le.trans hv)
  have ha : s * v s ≤ w s := hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith [mul_le_mul_of_nonneg_left hl hs.le,
    mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hst)]
-- END READER ratio

-- BEGIN READER power_bound
theorem power_bound {y u : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 2) (hu : 0 ≤ u)
    (h : y ≤ 1 + 2 * u) (n : ℕ) : y ^ n ≤ 1 + 4 ^ n * u := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih hy
    have h₂ := mul_le_mul_of_nonneg_left hy' (show 0 ≤ (4 : ℝ) ^ n * u by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num)
      (n := n)) hu
    rw [pow_succ, pow_succ]
    linarith
-- END READER power_bound

private theorem Ray.last (h : Ray m r w v z ρ R) {s : ℝ} (hs : s ∈ Icc (r - 1) r) :
    s ∈ Icc 0 r := ⟨by linarith [h.length, hs.1], hs.2⟩

-- BEGIN READER density
theorem density (h : Ray m r w v z ρ R) {s : ℝ} (hs : s ∈ Icc (r - 1) r) :
    w r ^ (m + 1) ≤ (1 + 4 ^ (m + 1) * ((r - s) / r)) * w s ^ (m + 1) ∧
    w s ≤ 2 * w (r - 1) := by
  have hr := h.length
  have h₀ := hs.1
  have h₁ := hs.2
  have ht : 0 < r - 1 := by linarith
  have h₂ := ht.trans_le h₀
  have hp : 0 < r := by linarith
  have hy : r / s ≤ 2 := (div_le_iff₀ h₂).mpr (by linarith)
  have hg : r / s ≤ 1 + 2 * ((r - s) / r) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ 2 * s - r by linarith)]
  have hw := h.nonneg s (h.last hs)
  constructor
  · have hk := power_bound (show 0 ≤ r / s by positivity) hy
      (div_nonneg (sub_nonneg.mpr h₁) hp.le) hg (m + 1)
    have hl := pow_le_pow_left₀ (h.nonneg r ⟨hp.le, le_rfl⟩)
      (ratio h h₂ h₁ le_rfl) (m + 1)
    rw [mul_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hk (pow_nonneg hw _))
  · apply (ratio h ht h₀ h₁).trans
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mpr (by linarith))
      (h.nonneg _ ⟨ht.le, by linarith⟩)
-- END READER density

/-- Coefficient in front of the weighted second derivative. -/
noncomputable def cost (m : ℕ) (r u : ℝ) :=
  4 ^ (m + 1) * (m + 1 : ℝ) * (2 * u) ^ m / r

-- BEGIN READER pointwise
theorem pointwise (h : Ray m r w v z ρ R) {s : ℝ} (hs : s ∈ Icc (r - 1) r) :
    w r ^ (m + 1) * ρ s ≤ R s * w s ^ (m + 1) +
      cost m r (w (r - 1)) * ((r - s) * -z s) := by
  have hr := h.length
  have hp : 0 < r := by linarith
  have ht := h.last hs
  obtain ⟨hρ, hR⟩ := h.bounds s ht
  obtain ⟨hw, hu⟩ := density h hs
  have h₀ := h.nonneg s ht
  have h₁ : ρ s * w s ^ (m + 1) ≤ (m + 1 : ℝ) * -z s * (2 * w (r - 1)) ^ m := by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul (h.jacobi s ht) (pow_le_pow_left₀ h₀ hu m) (pow_nonneg h₀ m)
      ((mul_nonneg hρ h₀).trans (h.jacobi s ht))
  have h₂ : 0 ≤ (4 : ℝ) ^ (m + 1) * ((r - s) / r) :=
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hs.2) hp.le)
  calc
    _ ≤ (1 + 4 ^ (m + 1) * ((r - s) / r)) * w s ^ (m + 1) * ρ s :=
      mul_le_mul_of_nonneg_right hw hρ
    _ = ρ s * w s ^ (m + 1) +
        (4 ^ (m + 1) * ((r - s) / r)) * (ρ s * w s ^ (m + 1)) := by ring
    _ ≤ R s * w s ^ (m + 1) + (4 ^ (m + 1) * ((r - s) / r)) *
        ((m + 1 : ℝ) * -z s * (2 * w (r - 1)) ^ m) :=
      add_le_add (mul_le_mul_of_nonneg_right hR (by positivity))
        (mul_le_mul_of_nonneg_left h₁ h₂)
    _ = _ := by unfold cost; ring
-- END READER pointwise

private theorem Ray.weighted (h : Ray m r w v z ρ R) :
    IntervalIntegrable (fun s => (r - s) * -z s) volume (r - 1) r := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
  exact (continuousOn_const.sub continuousOn_id).mul (h.cont.neg.mono fun _ ht => h.last ht)

-- BEGIN READER last_unit
theorem last_unit (h : Ray m r w v z ρ R) :
    (∫ s in (r - 1)..r, (r - s) * -z s) = v (r - 1) + w (r - 1) - w r := by
  let f := fun s => -((r - s) * v s + w s)
  have hf : ∀ s ∈ uIcc (r - 1) r, HasDerivAt f ((r - s) * -z s) s := by
    rw [uIcc_of_le (show r - 1 ≤ r by linarith)]
    intro s hs
    have ht := h.last hs
    have hh := ((((hasDerivAt_id' s).const_sub r).mul (h.second s ht)).add
      (h.first s ht)).neg
    exact hh.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf h.weighted]
  unfold f
  ring
-- END READER last_unit

-- BEGIN READER loss
theorem loss (h : Ray m r w v z ρ R) :
    (∫ s in (r - 1)..r, (r - s) * -z s) ≤ 2 * w (r - 1) := by
  rw [last_unit h]
  have hr := h.length
  have ht : 0 < r - 1 := by linarith
  have hw := h.nonneg (r - 1) ⟨ht.le, by linarith⟩
  have hv := tangent h ht (by linarith)
  have hh : v (r - 1) ≤ w (r - 1) := by
    apply le_of_mul_le_mul_left _ ht
    exact hv.trans (le_mul_of_one_le_left hw (by linarith))
  linarith [h.nonneg r ⟨by linarith, le_rfl⟩]
-- END READER loss

/-- A dimension-dependent constant, for m = n - 2. -/
noncomputable def coefficient (m : ℕ) : ℝ := 4 ^ (m + 1) * (m + 1 : ℝ) * 2 ^ (m + 1)

-- BEGIN READER radial_flux
theorem radial_flux (h : Ray m r w v z ρ R) :
    w r ^ (m + 1) * (∫ s in (r - 1)..r, ρ s) ≤
      (∫ s in (r - 1)..r, R s * w s ^ (m + 1)) +
        coefficient m / r * w (r - 1) ^ (m + 1) := by
  have hr := h.length
  have hp : 0 < r := by linarith
  have hb : r - 1 ≤ r := by linarith
  have sub : Icc (r - 1) r ⊆ Icc 0 r := fun _ ht => h.last ht
  have hw : ContinuousOn w (Icc 0 r) :=
    fun t ht => (h.first t ht).continuousAt.continuousWithinAt
  have hf : IntervalIntegrable (fun s => R s * w s ^ (m + 1)) volume (r - 1) r :=
    ContinuousOn.intervalIntegrable_of_Icc hb ((h.scalar.mul (hw.pow _)).mono sub)
  have hρ : IntervalIntegrable ρ volume (r - 1) r :=
    ContinuousOn.intervalIntegrable_of_Icc hb (h.radial.mono sub)
  let c := cost m r (w (r - 1))
  have hc : 0 ≤ c := by
    have ht := h.nonneg (r - 1) ⟨by linarith, hb⟩
    unfold c cost
    positivity
  have hi := intervalIntegral.integral_mono_on hb (hρ.const_mul (w r ^ (m + 1)))
    (hf.add (h.weighted.const_mul c)) (fun _ hs => pointwise h hs)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hf
    (h.weighted.const_mul c), intervalIntegral.integral_const_mul] at hi
  apply hi.trans
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (loss h) hc).trans_eq
  unfold c cost coefficient
  rw [mul_pow]
  ring
-- END READER radial_flux

end RicciFlow.Geometry.ExpanderFlux
