/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Integral.DivergenceForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Continuous distributional Gronwall

A weak derivative inequality yields an exponential comparison without assuming
absolute continuity. Explicit Lipschitz trapezoids compare short interval
integrals; continuity passes to point values and to the two endpoints.
-/

noncomputable section

namespace RicciFlow.Analysis

open MeasureTheory Set Filter
open scoped Topology ContDiff

private def clippedRamp (e x : ℝ) : ℝ := max 0 (min e x)

private theorem ramp_mono (e : ℝ) : Monotone (clippedRamp e) := by
  intro x y h
  exact max_le_max_left _ (min_le_min_left _ h)

private theorem ramp_lip (e : ℝ) : LipschitzWith 1 (clippedRamp e) := by
  exact (LipschitzWith.id.const_min e).const_max 0

private theorem ramp_zero {e x : ℝ} (he : 0 ≤ e) (hx : x ≤ 0) : clippedRamp e x = 0 := by
  simp [clippedRamp, min_eq_right (hx.trans he), max_eq_left hx]

private theorem ramp_cap {e x : ℝ} (he : 0 ≤ e) (hx : e ≤ x) : clippedRamp e x = e := by
  simp [clippedRamp, min_eq_left hx, max_eq_right he]

private theorem ramp_mid {e x : ℝ} (hx : 0 ≤ x) (hxe : x ≤ e) : clippedRamp e x = x := by
  simp [clippedRamp, min_eq_right hxe, max_eq_right hx]

private theorem ramp_hasDerivAt {e x : ℝ} (he : 0 < e) (hx0 : x ≠ 0) (hxe : x ≠ e) :
    HasDerivAt (clippedRamp e) (if x ∈ Ioo 0 e then 1 else 0) x := by
  by_cases hxl : x < 0
  · have hnot : x ∉ Ioo 0 e := by intro hx; linarith [hx.1]
    rw [ite_eq_right hnot]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hxl] with y hy
    exact ramp_zero he.le hy.le
  · have hxp : 0 < x := lt_of_le_of_ne (le_of_not_gt hxl) (Ne.symm hx0)
    by_cases hxu : x < e
    · rw [ite_eq_left ⟨hxp, hxu⟩]
      apply (hasDerivAt_id x).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hxp, eventually_lt_nhds hxu] with y hy0 hye
      exact ramp_mid hy0.le hye.le
    · have hex : e < x := lt_of_le_of_ne (le_of_not_gt hxu) (Ne.symm hxe)
      have hnot : x ∉ Ioo 0 e := by intro hx; linarith [hx.2]
      rw [ite_eq_right hnot]
      apply (hasDerivAt_const x e).congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hex] with y hy
      exact ramp_cap he.le hy.le

private def intervalTrapezoid (e s t x : ℝ) : ℝ := clippedRamp e (x - s) - clippedRamp e (x - t)

private theorem trapezoid_nonneg {e s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    0 ≤ intervalTrapezoid e s t x := by
  exact sub_nonneg.mpr (ramp_mono e (by linarith))

private theorem trapezoid_lip (e s t : ℝ) : LipschitzWith 2 (intervalTrapezoid e s t) := by
  have hs := (ramp_lip e).comp (LipschitzWith.id.sub (LipschitzWith.const s))
  have ht := (ramp_lip e).comp (LipschitzWith.id.sub (LipschitzWith.const t))
  convert hs.sub ht using 1 <;> norm_num [Function.comp_def]
  rfl

private theorem trapezoid_tsupport {e s t : ℝ} (he : 0 ≤ e) (hst : s ≤ t) :
    tsupport (intervalTrapezoid e s t) ⊆ Icc s (t + e) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  have hz : intervalTrapezoid e s t x = 0 := by
    rcases not_and_or.mp hn with hl | hu
    · have hxs : x - s ≤ 0 := by simp only [not_le] at hl; linarith
      have hxt : x - t ≤ 0 := by linarith
      simp [intervalTrapezoid, ramp_zero he hxs, ramp_zero he hxt]
    · have hxt : e ≤ x - t := by simp only [not_le] at hu; linarith
      have hxs : e ≤ x - s := by linarith
      simp [intervalTrapezoid, ramp_cap he hxs, ramp_cap he hxt]
  exact hx hz

private theorem trapezoid_hasDerivAt {e s t x : ℝ} (he : 0 < e)
    (hxs : x ≠ s) (hxse : x ≠ s + e) (hxt : x ≠ t) (hxte : x ≠ t + e) :
    HasDerivAt (intervalTrapezoid e s t)
      ((if x ∈ Ioo s (s + e) then 1 else 0) -
       (if x ∈ Ioo t (t + e) then 1 else 0)) x := by
  have hs0 : x - s ≠ 0 := sub_ne_zero.mpr hxs
  have hse : x - s ≠ e := by intro h; apply hxse; linarith
  have ht0 : x - t ≠ 0 := sub_ne_zero.mpr hxt
  have hte : x - t ≠ e := by intro h; apply hxte; linarith
  have hs := (ramp_hasDerivAt he hs0 hse).comp x ((hasDerivAt_id x).sub_const s)
  have ht := (ramp_hasDerivAt he ht0 hte).comp x ((hasDerivAt_id x).sub_const t)
  convert hs.sub ht using 1 <;> simp only [Function.comp_def, Set.mem_Ioo, sub_pos,
    sub_lt_iff_lt_add, add_comm, mul_one, id_eq]
  rfl
private theorem integral_mul_deriv_trapezoid {H : ℝ → ℝ} {e s t : ℝ}
    (he : 0 < e)
    (hs : IntegrableOn H (Ioo s (s + e)))
    (ht : IntegrableOn H (Ioo t (t + e))) :
    (∫ x, H x * deriv (intervalTrapezoid e s t) x) =
      (∫ x in s..s + e, H x) - ∫ x in t..t + e, H x := by
  have hne (z : ℝ) : ∀ᵐ x ∂volume, x ≠ z := volume.ae_ne z
  have heq : (fun x => H x * deriv (intervalTrapezoid e s t) x) =ᵐ[volume]
      (fun x => (Ioo s (s + e)).indicator H x - (Ioo t (t + e)).indicator H x) := by
    filter_upwards [hne s, hne (s + e), hne t, hne (t + e)] with x hxs hxse hxt hxte
    rw [(trapezoid_hasDerivAt he hxs hxse hxt hxte).deriv]
    by_cases hsx : x ∈ Ioo s (s + e) <;> by_cases htx : x ∈ Ioo t (t + e) <;>
      simp [hsx, htx]
  rw [integral_congr_ae heq, integral_sub ((integrable_indicator_iff measurableSet_Ioo).mpr hs)
    ((integrable_indicator_iff measurableSet_Ioo).mpr ht), integral_indicator measurableSet_Ioo,
    integral_indicator measurableSet_Ioo]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (by linarith : s ≤ s + e),
    intervalIntegral.integral_of_le (by linarith : t ≤ t + e)]
private theorem interval_compare {H : ℝ → ℝ} {a b s t e : ℝ}
    (hH : ContinuousOn H (Ioo a b))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∀ x, 0 ≤ η x) → 0 ≤ ∫ x, H x * deriv η x)
    (has : a < s) (hst : s ≤ t) (he : 0 < e) (hte : t + e < b) :
    (∫ x in t..t + e, H x) ≤ ∫ x in s..s + e, H x := by
  have hsupp := trapezoid_tsupport he.le hst
  have hsub : Icc s (t + e) ⊆ Ioo a b := by
    intro x hx
    exact ⟨has.trans_le hx.1, hx.2.trans_lt hte⟩
  have hc : HasCompactSupport (intervalTrapezoid e s t) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hw := DifferentialGeometry.Analysis.integral_mul_add_fderiv_nonneg_of_contDiff_test
    (μ := volume) isOpen_Ioo (b := fun _ : ℝ => 0)
    (continuousOn_const.locallyIntegrableOn measurableSet_Ioo)
    (hH.locallyIntegrableOn measurableSet_Ioo)
    (fun η hη hηc hηs hη0 => by
      simpa only [zero_mul, mul_zero, zero_add, fderiv_eq_deriv_mul, mul_comm] using
        hweak η hη hηc hηs hη0)
    (trapezoid_lip e s t).locallyLipschitz.locallyLipschitzOn hc
    (hsupp.trans hsub) (trapezoid_nonneg hst)
  simp only [zero_mul, zero_add, fderiv_eq_deriv_mul, mul_comm] at hw
  have hsint : IntegrableOn H (Ioo s (s + e)) := by
    apply ((hH.mono ?_).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    intro x hx
    exact hsub ⟨hx.1, hx.2.trans (by linarith)⟩
  have htint : IntegrableOn H (Ioo t (t + e)) := by
    apply ((hH.mono ?_).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    intro x hx
    exact hsub ⟨hst.trans hx.1, hx.2⟩
  rw [integral_mul_deriv_trapezoid he hsint htint] at hw
  linarith

private theorem tendsto_average {H : ℝ → ℝ} {a b x : ℝ}
    (hH : ContinuousOn H (Ioo a b)) (hx : x ∈ Ioo a b) :
    Tendsto (fun e : ℝ => e⁻¹ * ∫ y in x..x + e, H y) (𝓝[>] 0) (𝓝 (H x)) := by
  have hd := intervalIntegral.integral_hasDerivAt_right (f := H) (a := x) (b := x)
    (by simp)
    (hH.stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hH.continuousAt (isOpen_Ioo.mem_nhds hx))
  simpa only [intervalIntegral.integral_same, sub_zero, smul_eq_mul] using
    hd.tendsto_slope_zero_right

/-- A continuous function on an open interval is antitone if its distributional
derivative is nonpositive. Only nonnegative smooth compact tests are required. -/
theorem antitoneOn_Ioo_of_integral_mul_deriv_nonneg {H : ℝ → ℝ} {a b : ℝ}
    (hH : ContinuousOn H (Ioo a b))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∀ x, 0 ≤ η x) → 0 ≤ ∫ x, H x * deriv η x) :
    AntitoneOn H (Ioo a b) := by
  intro s hs t ht hst
  apply le_of_tendsto_of_tendsto (tendsto_average hH ht) (tendsto_average hH hs)
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with e he
  exact mul_le_mul_of_nonneg_left
    (interval_compare hH hweak hs.1 hst he.1 (by linarith [he.2])) (inv_nonneg.mpr he.1.le)

/-- Continuity extends distributional antitonicity to both ordinary endpoints
of a nondegenerate closed interval. -/
theorem antitoneOn_Icc_of_integral_mul_deriv_nonneg {H : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hH : ContinuousOn H (Icc a b))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∀ x, 0 ≤ η x) → 0 ≤ ∫ x, H x * deriv η x) :
    AntitoneOn H (Icc a b) := by
  have hi := antitoneOn_Ioo_of_integral_mul_deriv_nonneg (hH.mono Ioo_subset_Icc_self) hweak
  have ha : ClusterPt a (𝓟 (Ioo a b)) := by
    apply mem_closure_iff_clusterPt.mp
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  have hm := hi.dual_right.insert_of_continuousWithinAt ha
    ((hH a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self)
  have hleft : insert a (Ioo a b) ⊆ Icc a b := by
    rintro x (rfl | hx)
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hx.1.le, hx.2.le⟩
  have hb : ClusterPt b (𝓟 (insert a (Ioo a b))) := by
    apply mem_closure_iff_clusterPt.mp
    apply closure_mono (subset_insert a _)
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩
  have hm' := hm.insert_of_continuousWithinAt hb
    ((hH b ⟨hab.le, le_rfl⟩).mono hleft)
  have heq : insert b (insert a (Ioo a b)) = Icc a b := by
    ext x
    constructor
    · rintro (rfl | hx)
      · exact ⟨hab.le, le_rfl⟩
      · exact hleft hx
    · intro hx
      by_cases hxb : x = b
      · exact Or.inl hxb
      by_cases hxa : x = a
      · exact Or.inr (Or.inl hxa)
      exact Or.inr (Or.inr ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa),
        lt_of_le_of_ne hx.2 hxb⟩)
  rw [heq] at hm'
  exact hm'

/-- Distributional Gronwall for a continuous real function. The weak inequality
is written as one compact integral. Neither nonnegativity nor absolute continuity
of the function is assumed; the constant may have either sign. -/
theorem exp_bound_of_distribution_le {F : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∀ x, 0 ≤ η x) →
        0 ≤ ∫ x, F x * (deriv η x + c * η x))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    F t ≤ Real.exp (c * (t - s)) * F s := by
  let H : ℝ → ℝ := fun x => Real.exp (-c * x) * F x
  have hH : ContinuousOn H (Icc a b) :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (-c * x))).continuousOn.mul hF
  have hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∀ x, 0 ≤ η x) → 0 ≤ ∫ x, H x * deriv η x := by
    intro η hη hηc hηs hη0
    let θ : ℝ → ℝ := fun x => Real.exp (-c * x) * η x
    have hθ : ContDiff ℝ ∞ θ := by dsimp [θ]; fun_prop
    have hθc : HasCompactSupport θ := hηc.mul_left
    have hθs : tsupport θ ⊆ Ioo a b := tsupport_mul_subset_right.trans hηs
    have hθ0 (x : ℝ) : 0 ≤ θ x := mul_nonneg (Real.exp_pos _).le (hη0 x)
    have hd (x : ℝ) : deriv θ x =
        Real.exp (-c * x) * deriv η x - c * Real.exp (-c * x) * η x := by
      have hp := (((hasDerivAt_id x).const_mul (-c)).exp).mul
        ((hη.differentiable (by simp) x).hasDerivAt)
      exact hp.deriv.trans (by simp only [id_eq]; ring)
    have hi := hweak θ hθ hθc hθs hθ0
    have heq : (fun x => F x * (deriv θ x + c * θ x)) =
        (fun x => H x * deriv η x) := by
      funext x
      rw [hd]
      dsimp [θ, H]
      ring
    rwa [heq] at hi
  have hm := antitoneOn_Icc_of_integral_mul_deriv_nonneg hab hH hw hs ht hst
  change Real.exp (-c * t) * F t ≤ Real.exp (-c * s) * F s at hm
  calc
    F t = Real.exp (c * t) * (Real.exp (-c * t) * F t) := by
      rw [← mul_assoc, ← Real.exp_add, show c * t + -c * t = 0 by ring,
        Real.exp_zero, one_mul]
    _ ≤ Real.exp (c * t) * (Real.exp (-c * s) * F s) :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ = Real.exp (c * (t - s)) * F s := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

end RicciFlow.Analysis
