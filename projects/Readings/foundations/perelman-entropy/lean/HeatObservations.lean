/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two heat observations and one crossing

The comparison on the line uses an ordered displacement, equality of means and
a threshold test. The probability law on the line in this calculation can be
arbitrary. The book supplies the Gaussian law, the Lipschitz hypothesis and the
geometric passage to limits. Additional results describe the deficit.
-/

noncomputable section

namespace RicciFlow.Bamler.HeatObservations

open MeasureTheory Filter Set

/-- The normalized quantile falls behind the comparison line at a monotone rate. -/
-- BEGIN READER displacement
theorem displacement (w : ℝ → ℝ) (c : ℝ)
    (hw : ∀ x y, x ≤ y → w y - w x ≤ y - x) :
    Monotone (fun x => x + c - w x) := by
  intro x y hxy
  dsimp
  linarith [hw x y hxy]
-- END READER displacement

/-- An increasing transformation of the two readings preserves the order
on whichever side of the cut has a definite sign. -/
-- BEGIN READER one_crossing
theorem one_crossing {w v ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (h : Monotone (fun x => v x - w x)) (c : ℝ) :
    (∀ x, c ≤ x → ψ (w x) ≤ ψ (v x)) ∨
      (∀ x, x < c → ψ (v x) ≤ ψ (w x)) := by
  rcases le_total (w c) (v c) with hc | hc
  · left
    intro x hx
    exact hψ (by linarith [show v c - w c ≤ v x - w x from h hx])
  · right
    intro x hx
    exact hψ (by linarith [show v x - w x ≤ v c - w c from h hx.le])
-- END READER one_crossing

/-- A randomized decision cannot earn more than its threshold price plus
the positive excess above that price. -/
-- BEGIN READER threshold_point
theorem threshold_point {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (z t : ℝ) :
    a * z ≤ a * t + max (z - t) 0 := by
  rcases le_total z t with h | h
  · linarith [mul_le_mul_of_nonneg_left h ha.1, le_max_right (z - t) 0]
  · linarith [mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr h), le_max_left (z - t) 0]
-- END READER threshold_point

/-- Integrated threshold bound, with the hinge term kept explicit. -/
-- BEGIN READER threshold
theorem threshold {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A Z : X → ℝ} (hA : ∀ x, A x ∈ Icc (0 : ℝ) 1) (ia : Integrable A μ)
    (iz : Integrable (fun x => A x * Z x) μ) (t : ℝ)
    (ih : Integrable (fun x => max (Z x - t) 0) μ) :
    (∫ x, A x * Z x ∂μ) ≤ (∫ x, A x ∂μ) * t + ∫ x, max (Z x - t) 0 ∂μ := by
  rw [← integral_mul_const, ← integral_add (ia.mul_const t) ih]
  exact integral_mono iz ((ia.mul_const t).add ih) (fun x => threshold_point (hA x) _ _)
-- END READER threshold

/-- On the rearranged line an upper ray earns exactly the threshold bound. -/
-- BEGIN READER upper_ray
theorem upper_ray {γ : Measure ℝ} {Q : ℝ → ℝ} (hq : Monotone Q) (c : ℝ)
    (i1 : Integrable ((Ici c).indicator (fun _ => (1 : ℝ))) γ)
    (ih : Integrable (fun x => max (Q x - Q c) 0) γ) :
    (∫ x in Ici c, Q x ∂γ) =
      (∫ x, (Ici c).indicator (fun _ => (1 : ℝ)) x ∂γ) * Q c +
        ∫ x, max (Q x - Q c) 0 ∂γ := by
  rw [← integral_indicator measurableSet_Ici, ← integral_mul_const,
    ← integral_add (i1.mul_const (Q c)) ih]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : c ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx), indicator_of_mem (mem_Ici.mpr hx),
      max_eq_left (sub_nonneg.mpr (hq hx))]
    ring
  · rw [indicator_of_notMem (show x ∉ Ici c from hx), indicator_of_notMem (show x ∉ Ici c from hx),
      max_eq_right (sub_nonpos.mpr (hq (le_of_not_ge hx)))]
    ring
-- END READER upper_ray

/-- Equal means allow the sign on the lower ray to decide the upper ray. -/
-- BEGIN READER tail_integral
theorem tail_integral {γ : Measure ℝ} {Q M : ℝ → ℝ} (iq : Integrable Q γ)
    (im : Integrable M γ) (he : ∫ x, Q x ∂γ = ∫ x, M x ∂γ)
    (c : ℝ) (hc : (∀ x, c ≤ x → Q x ≤ M x) ∨ (∀ x, x < c → M x ≤ Q x)) :
    (∫ x in Ici c, Q x ∂γ) ≤ ∫ x in Ici c, M x ∂γ := by
  rcases hc with h | h
  · exact setIntegral_mono_on iq.integrableOn im.integrableOn measurableSet_Ici h
  · have hl : (∫ x in Iio c, M x ∂γ) ≤ ∫ x in Iio c, Q x ∂γ :=
      setIntegral_mono_on im.integrableOn iq.integrableOn measurableSet_Iio h
    have ha := integral_add_compl measurableSet_Ici iq (s := Ici c)
    have hb := integral_add_compl measurableSet_Ici im (s := Ici c)
    rw [compl_Ici] at ha hb
    linarith
-- END READER tail_integral

/-- Two-observation comparison from the law of the conditional probability.
It suffices to match just the hinge at the selected cut. -/
-- BEGIN READER two_observations
theorem two_observations {X : Type*} [MeasurableSpace X] {μ : Measure X} {γ : Measure ℝ}
    {A Z : X → ℝ} {w v ψ : ℝ → ℝ} {c : ℝ}
    (hA : ∀ x, A x ∈ Icc (0 : ℝ) 1) (ia : Integrable A μ)
    (iz : Integrable (fun x => A x * Z x) μ)
    (i1 : Integrable ((Ici c).indicator (fun _ => (1 : ℝ))) γ)
    (hmass : ∫ x, A x ∂μ = ∫ x, (Ici c).indicator (fun _ => (1 : ℝ)) x ∂γ)
    (hψ : Monotone ψ) (hw : Monotone w) (hd : Monotone (fun x => v x - w x))
    (iq : Integrable (ψ ∘ w) γ) (im : Integrable (ψ ∘ v) γ)
    (he : ∫ x, ψ (w x) ∂γ = ∫ x, ψ (v x) ∂γ)
    (ih : Integrable (fun x => max (Z x - ψ (w c)) 0) μ)
    (ij : Integrable (fun x => max (ψ (w x) - ψ (w c)) 0) γ)
    (hlaw : ∫ x, max (Z x - ψ (w c)) 0 ∂μ = ∫ x, max (ψ (w x) - ψ (w c)) 0 ∂γ) :
    (∫ x, A x * Z x ∂μ) ≤ ∫ x in Ici c, ψ (v x) ∂γ := by
  have h := threshold hA ia iz (ψ (w c)) ih
  rw [hmass, hlaw] at h
  exact h.trans ((upper_ray (hψ.comp hw) c i1 ij).symm.le.trans
    (tail_integral iq im he c (one_crossing hψ hd c)))
-- END READER two_observations


/-- The integrated gap against an increasing weight equals an integral
with the weight centered at the crossing. -/
-- BEGIN READER centered_gap
theorem centered_gap {γ : Measure ℝ} (u d : ℝ → ℝ) (c : ℝ)
    (id : Integrable d γ) (hd : ∫ x, d x ∂γ = 0)
    (iu : Integrable (fun x => u x * d x) γ) :
    (∫ x, (u x - u c) * d x ∂γ) = ∫ x, u x * d x ∂γ := by
  simp only [sub_mul]
  rw [integral_sub iu (id.const_mul (u c)), integral_const_mul, hd, mul_zero, sub_zero]
-- END READER centered_gap

/-- A sign change with zero integral gives comparison for every increasing
weight, including a noisy reading at an intermediate time. -/
-- BEGIN READER weighted_gap
theorem weighted_gap {γ : Measure ℝ} (u d : ℝ → ℝ) (c : ℝ)
    (id : Integrable d γ) (hd : ∫ x, d x ∂γ = 0)
    (iu : Integrable (fun x => u x * d x) γ)
    (hu : Monotone u) (hl : ∀ x, x < c → d x ≤ 0) (hr : ∀ x, c < x → 0 ≤ d x) :
    0 ≤ ∫ x, u x * d x ∂γ := by
  rw [← centered_gap u d c id hd iu]
  apply integral_nonneg
  intro x
  rcases lt_trichotomy x c with h | rfl | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu h.le)) (hl _ h)
  · simp
  · exact mul_nonneg (sub_nonneg.mpr (hu h.le)) (hr _ h)
-- END READER weighted_gap

/-- A strictly increasing weight detects every nonzero difference
with one crossing and equal means. -/
-- BEGIN READER weighted_rigidity
theorem weighted_rigidity {γ : Measure ℝ} (u d : ℝ → ℝ) (c : ℝ)
    (id : Integrable d γ) (hd : ∫ x, d x ∂γ = 0)
    (iu : Integrable (fun x => u x * d x) γ)
    (hu : StrictMono u) (hl : ∀ x, x ≤ c → d x ≤ 0) (hr : ∀ x, c ≤ x → 0 ≤ d x)
    (he : ∫ x, u x * d x ∂γ = 0) :
    d =ᵐ[γ] 0 := by
  have hi : Integrable (fun x => (u x - u c) * d x) γ := by
    simp only [sub_mul]
    exact iu.sub (id.const_mul (u c))
  have hn : 0 ≤ fun x => (u x - u c) * d x := by
    intro x
    rcases le_total x c with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu.monotone h)) (hl _ h)
    · exact mul_nonneg (sub_nonneg.mpr (hu.monotone h)) (hr _ h)
  have h0 := (centered_gap u d c id hd iu).trans he
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn hi).mp h0] with x hx
  change (u x - u c) * d x = 0 at hx
  change d x = 0
  rcases mul_eq_zero.mp hx with h | h
  · have heq := hu.injective (sub_eq_zero.mp h)
    subst x
    exact le_antisymm (hl _ le_rfl) (hr _ le_rfl)
  · exact h
-- END READER weighted_rigidity

/-- A signed difference with mean zero and a small one-sided defect has
a small integral of its absolute value. The set s can be either ray. -/
-- BEGIN READER absolute_gap
theorem absolute_gap {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {s : Set X} (hs : MeasurableSet s) {d : X → ℝ} (id : Integrable d μ)
    (hd : ∫ x, d x ∂μ = 0) {C D : ℝ} (hc : 0 ≤ C)
    (hp : ∀ x ∈ s, 0 ≤ d x) (hq : ∀ x ∉ s, d x ≤ C)
    (he : (∫ x in s, d x ∂μ) ≤ D) : (∫ x, |d x| ∂μ) ≤ 2 * D + 2 * C := by
  have ha : Integrable (fun x => |d x| + d x) μ := id.abs.add id
  have hb : Integrable (fun x => 2 * s.indicator d x + 2 * C) μ :=
    ((id.indicator hs).const_mul 2).add (integrable_const _)
  have h : ∀ x, |d x| + d x ≤ 2 * s.indicator d x + 2 * C := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, abs_of_nonneg (hp x hx)]
      linarith
    · rw [indicator_of_notMem hx, abs_eq_max_neg]
      rcases le_total 0 (d x) with hh | hh
      · rw [max_eq_left (by linarith : -d x ≤ d x)]
        linarith [hq x hx]
      · rw [max_eq_right (by linarith : d x ≤ -d x)]
        linarith
  have h1 := integral_mono ha hb h
  rw [integral_add id.abs id, hd, add_zero,
    integral_add ((id.indicator hs).const_mul 2) (integrable_const _),
    integral_const_mul, integral_indicator hs, integral_const] at h1
  simpa using h1.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)) _)
-- END READER absolute_gap

/-- The gap to the best pointwise choice at a fair threshold is exactly
the margin on wrong decisions. -/
-- BEGIN READER margin
theorem margin (p : ℝ) (a : ℝ) (ha : a = 0 ∨ a = 1) :
    max (p - 1 / 2) 0 - a * (p - 1 / 2) =
      |p - 1 / 2| * |a - if 1 / 2 ≤ p then 1 else 0| := by
  split
  next hp =>
    rw [max_eq_left (sub_nonneg.mpr hp), abs_of_nonneg (sub_nonneg.mpr hp)]
    rcases ha with rfl | rfl <;> simp
  next hp =>
    have hh := (lt_of_not_ge hp).le
    rw [max_eq_right (sub_nonpos.mpr hh), abs_of_nonpos (sub_nonpos.mpr hh)]
    rcases ha with rfl | rfl <;> simp
-- END READER margin


/-- The price of a wrong prediction outside a narrow band controls the
total number of wrong predictions, up to the mass in the band. -/
-- BEGIN READER count_errors
theorem count_errors {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (loss err : X → ℝ) (he : Integrable err μ)
    (hm : Integrable (fun x => loss x * err x) μ)
    (hn : ∀ x, 0 ≤ loss x) (h : ∀ x, err x ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 < r)
    (hb : Integrable ({x | loss x ≤ r}.indicator (fun _ => (1 : ℝ))) μ)
    (hs : MeasurableSet {x | loss x ≤ r}) :
    (∫ x, err x ∂μ) ≤ μ.real {x | loss x ≤ r} + (∫ x, loss x * err x ∂μ) / r := by
  let s := {x | loss x ≤ r}
  have hpoint : ∀ x, err x ≤ s.indicator (fun _ => (1 : ℝ)) x + loss x * err x / r := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      exact (h x).2.trans (le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (hn x) (h x).1) hr.le))
    · rw [indicator_of_notMem hx, zero_add, le_div_iff₀ hr, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge hx) (h x).1
  have hsum := integral_mono he (hb.add (hm.div_const r)) hpoint
  simp only [Pi.add_apply] at hsum
  rw [integral_add hb (hm.div_const r), integral_div] at hsum
  have hc : (∫ x, {x | loss x ≤ r}.indicator (fun _ => (1 : ℝ)) x ∂μ) =
      μ.real {x | loss x ≤ r} := integral_indicator_one hs
  rw [hc] at hsum
  exact hsum
-- END READER count_errors

/-- A product of bounded observations changes by at most the sum of
the changes in its factors. -/
-- BEGIN READER product_error
theorem product_error {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hprod : |∏ j ∈ s, f j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hf j)
    have h1 := mul_le_of_le_one_right (abs_nonneg (f i - g i)) hprod
    have h2 := mul_le_of_le_one_left (abs_nonneg ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)) (hg i)
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
      (f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add h1 (h2.trans ih)
-- END READER product_error

/-- Replace one factor in a product of nonnegative increasing weights,
using upper-tail domination in its weighted form. -/
-- BEGIN READER replace_factor
theorem replace_factor {γ : Measure ℝ} {f g w v : ℝ → ℝ}
    (hw : Monotone w) (hv : Monotone v) (nw : ∀ x, w x ∈ Icc (0 : ℝ) 1)
    (nv : ∀ x, v x ∈ Icc (0 : ℝ) 1)
    (h : ∀ u : ℝ → ℝ, Monotone u → (∀ x, u x ∈ Icc (0 : ℝ) 1) →
      (∫ x, u x * f x ∂γ) ≤ ∫ x, u x * g x ∂γ) :
    (∫ x, w x * (v x * f x) ∂γ) ≤ ∫ x, w x * (v x * g x) ∂γ := by
  have hm : Monotone (fun x => w x * v x) := by
    intro x y hxy
    exact mul_le_mul (hw hxy) (hv hxy) (nv x).1 (nw y).1
  simp only [← mul_assoc]
  exact h _ hm (fun x => ⟨mul_nonneg (nw x).1 (nv x).1,
    (mul_le_of_le_one_right (nw x).1 (nv x).2).trans (nw x).2⟩)
-- END READER replace_factor

/-- The conditional probability of a normal observation preserves
monotonicity when the input has a nonnegative coefficient. -/
-- BEGIN READER monotone_transition
theorem monotone_transition {γ : Measure ℝ} {f : ℝ → ℝ} (hf : Monotone f)
    {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (hi : ∀ x, Integrable (fun z => f (a * x + b * z)) γ) :
    Monotone (fun x => ∫ z, f (a * x + b * z) ∂γ) := by
  intro x y hxy
  exact integral_mono (hi x) (hi y)
    (fun z => hf (add_le_add_left (mul_le_mul_of_nonneg_left hxy ha) _))
-- END READER monotone_transition

/-- A faster initial part of the clock raises the squared correlation. -/
-- BEGIN READER faster_clock
theorem faster_clock {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    a / b < (2 * a - a ^ 2 / 2) / (2 * b - b ^ 2 / 2) := by
  have hp := ha.trans hab
  have hq : 0 < 2 * b - b ^ 2 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hb hp.le]
  rw [div_lt_div_iff₀ hp hq]
  nlinarith only [mul_pos (mul_pos ha hp) (sub_pos.mpr hab)]
-- END READER faster_clock

end RicciFlow.Bamler.HeatObservations
