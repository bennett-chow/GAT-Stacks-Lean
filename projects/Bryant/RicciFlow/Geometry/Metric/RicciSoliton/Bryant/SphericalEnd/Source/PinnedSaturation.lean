/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth contractive cutoffs for norming cylinder observables -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ContDiff Interval
namespace BryantBlueprint.SphericalEnd

/-- A smooth contraction fixes a central interval and is exactly constant on
each of the two tails. Its bound is the radius of the larger interval. -/
theorem exists_smooth_saturating_contraction {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ LipschitzWith 1 k ∧ Monotone k ∧ EqOn k id (Icc (-a) a) ∧
      EqOn k (fun _ => k b) (Ici b) ∧ EqOn k (fun _ => k (-b)) (Iic (-b)) ∧
      ∀ x, |k x| ≤ b := by
  let χ : ContDiffBump (0 : ℝ) := ⟨a,b,ha,hab⟩
  let k := fun t : ℝ => ∫ u in 0..t, χ u
  have hd (t : ℝ) : HasDerivAt k (χ t) t := intervalIntegral.integral_hasDerivAt_right
    (χ.continuous.intervalIntegrable 0 t) (χ.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
    χ.continuous.continuousAt
  have hk : ContDiff ℝ ∞ k := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt,(funext fun t => (hd t).deriv) ▸ χ.contDiff⟩
  have hL : LipschitzWith 1 k := lipschitzWith_of_nnnorm_deriv_le
    (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]
      change |χ t| ≤ 1
      rw [abs_of_nonneg χ.nonneg]
      exact χ.le_one
  have hfix : EqOn k id (Icc (-a) a) := by
    intro x hx
    have hseg : [[0,x]] ⊆ Icc (-a) a := uIcc_subset_Icc ⟨by linarith,ha.le⟩ hx
    change (∫ u in 0..x, χ u) = x
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun u hu =>
      χ.one_of_mem_closedBall (by
        change dist u 0 ≤ a
        rw [Real.dist_0_eq_abs]
        exact abs_le.mpr (hseg hu))),intervalIntegral.integral_const]
    simp
  have hc {x y : ℝ} (h : ∀ z ∈ [[x,y]], b ≤ |z|) : k y = k x := by
    have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := k) (a := x) (b := y) (fun z _ => hd z) (χ.continuous.intervalIntegrable _ _)
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun z hz =>
      χ.zero_of_le_dist (by simpa only [Real.dist_0_eq_abs] using h z hz)),
      intervalIntegral.integral_zero] at hv
    linarith
  have hr : EqOn k (fun _ => k b) (Ici b) := by
    intro x hx
    apply hc
    rw [uIcc_of_le hx]
    exact fun z hz => hz.1.trans (le_abs_self _)
  have hl : EqOn k (fun _ => k (-b)) (Iic (-b)) := by
    intro x hx
    apply hc
    rw [uIcc_of_ge hx]
    exact fun z hz => by linarith only [neg_le_abs z,hz.2]
  have hmono : Monotone k := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv.symm ▸ χ.nonneg)
  refine ⟨k,hk,hL,hmono,hfix,hr,hl,fun x => ?_⟩
  have hbnd (x : ℝ) : |k x| ≤ |x| := by
    have h := hL.dist_le_mul x 0
    have hk0 : k 0 = 0 := by simp [k]
    simpa [Real.dist_eq,hk0] using h
  rcases le_total b x with h | h
  · rw [hr h]
    exact (hbnd b).trans_eq (abs_of_pos (ha.trans hab))
  rcases le_total x (-b) with h' | h'
  · rw [hl h']
    exact (hbnd (-b)).trans_eq (by rw [abs_neg,abs_of_pos (ha.trans hab)])
  exact (hbnd x).trans (abs_le.mpr ⟨h',h⟩)

/-- Saturating latitude before the two poles gives a globally smooth real
function of the ambient inner product, equal to ordinary latitude at all
latitudes between minus and plus pi over eight. -/
theorem exists_smooth_latitude_function :
    ∃ (g k : ℝ → ℝ), ContDiff ℝ ∞ g ∧ LipschitzWith 1 k ∧ Monotone k ∧
      (∀ x, g x = k (Real.arcsin x)) ∧ EqOn k id (Icc (-(Real.pi / 8)) (Real.pi / 8)) ∧
      ∀ x, |g x| ≤ Real.pi / 4 := by
  obtain ⟨k,hk,hL,hmono,hfix,hr,hl,hbound⟩ := exists_smooth_saturating_contraction
    (a := Real.pi / 8) (b := Real.pi / 4) (by positivity) (by linarith [Real.pi_pos])
  refine ⟨k ∘ Real.arcsin,k,contDiff_iff_contDiffAt.mpr (fun x => ?_),hL,hmono,fun _ => rfl,
    hfix,fun x => hbound _⟩
  by_cases hx : x = -1
  · subst x
    have hlt : Real.arcsin (-1) < -(Real.pi / 4) := by
      rw [Real.arcsin_neg_one]
      linarith [Real.pi_pos]
    apply (contDiffAt_const (c := k (-(Real.pi / 4)))).congr_of_eventuallyEq
    filter_upwards [Real.continuous_arcsin.continuousAt (Iio_mem_nhds hlt)] with y hy
    exact hl (le_of_lt (show Real.arcsin y < -(Real.pi / 4) from hy))
  by_cases hx' : x = 1
  · subst x
    have hlt : Real.pi / 4 < Real.arcsin 1 := by rw [Real.arcsin_one]; linarith [Real.pi_pos]
    apply (contDiffAt_const (c := k (Real.pi / 4))).congr_of_eventuallyEq
    filter_upwards [Real.continuous_arcsin.continuousAt (Ioi_mem_nhds hlt)] with y hy
    exact hr (le_of_lt (show Real.pi / 4 < Real.arcsin y from hy))
  exact hk.contDiffAt.comp x (Real.contDiffAt_arcsin hx hx')

end BryantBlueprint.SphericalEnd
