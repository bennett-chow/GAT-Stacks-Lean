/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section13
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Covering.OneDim
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Proof of the full weak-solution unit parabolic energy estimate (Section 13, line 13248)

This file proves `GenericTypeI.Sec13UnitParabolicEnergyEstimateStatement`
(`paper/generic-type-i.tex`, lines 13248–13285, stand-alone theorem `unit-parabolic-form`)
unconditionally using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The proof proceeds without separability assumptions on `H` or `V`:
1. **Time mollification in Banach/Hilbert spaces**: using an explicit `C¹` polynomial kernel
   supported on `[-1, 0]`, we prove `L²`-approximation and the integration-by-parts product rule
   for arbitrary weak pairs `(uH, u, u')` with `u ∈ L²(I; V)` and `u' ∈ L²(I; V*)`.
2. **Part 1 (weak a priori energy estimate)**: applying the weak product rule to `(uH, u, u')`
   yields the exponential energy identity, coercivity/Young bounds, and the uniform `sup_I ‖uH‖`
   and `L²(I; V)` estimates.
3. **Lions' projection theorem**: proved directly on `L²(I; V)` via Fréchet–Riesz representation
   and Hahn–Banach (`exists_extension_norm_eq`), requiring no countable Galerkin basis.
4. **Part 2 (homogeneous evolutions and `H → H` perturbation bound)**: Lions' projection theorem
   produces `u ∈ L²(I; V)` solving the weak variational equation; mollification and the strong
   energy identity produce the continuous representative `uH ∈ C(I; H)` with `uH a = h`;
   Part 1 yields uniqueness and bounded linearity of `UB, U0 : H →L[ℝ] H`; pairing `(uB - u0)`
   against the time-reversed adjoint solution of `L.flip` gives `‖UB - U0‖ ≤ C * δ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace GenericTypeI

/-! ### Section 1: Explicit `C¹` mollifier and `L²` convergence -/

private def mollKernel (x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 0 then 30 * x ^ 2 * (1 + x) ^ 2 else 0

private def mollKernelDeriv (x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 0 then 60 * x * (1 + x) * (1 + 2 * x) else 0

private lemma mollKernel_nonneg (x : ℝ) : 0 ≤ mollKernel x := by
  unfold mollKernel
  split_ifs
  · positivity
  · exact le_rfl

private lemma mollKernel_eq_zero_of_lt {x : ℝ} (hx : x < -1) : mollKernel x = 0 := by
  unfold mollKernel
  split_ifs with h
  · linarith [h.1]
  · rfl

private lemma mollKernel_eq_zero_of_gt {x : ℝ} (hx : 0 < x) : mollKernel x = 0 := by
  unfold mollKernel
  split_ifs with h
  · linarith [h.2]
  · rfl

private lemma mollKernel_eq_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : mollKernel x = 0 := by
  by_cases h : x < -1
  · exact mollKernel_eq_zero_of_lt h
  · have hx1 : x = -1 := le_antisymm hx (not_lt.mp h)
    subst hx1
    simp [mollKernel]

private lemma mollKernel_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : mollKernel x = 0 := by
  by_cases h : 0 < x
  · exact mollKernel_eq_zero_of_gt h
  · have hx0 : x = 0 := le_antisymm (not_lt.mp h) hx
    subst hx0
    simp [mollKernel]

private lemma mollKernel_le (x : ℝ) : mollKernel x ≤ 30 := by
  unfold mollKernel
  split_ifs with h
  · have h1 : x ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
    have h2 : (1 + x) ^ 2 ≤ 1 := by nlinarith [h.1, h.2]
    nlinarith
  · norm_num

private lemma mollKernelDeriv_abs_le (x : ℝ) : |mollKernelDeriv x| ≤ 180 := by
  unfold mollKernelDeriv
  split_ifs with h
  · have hx : |x| ≤ 1 := abs_le.mpr ⟨h.1, by linarith [h.2]⟩
    have h1x : |1 + x| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    have h2x : |1 + 2 * x| ≤ 1 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    calc |60 * x * (1 + x) * (1 + 2 * x)|
        = 60 * |x| * |1 + x| * |1 + 2 * x| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
      _ ≤ 60 * 1 * 1 * 1 := by gcongr
      _ ≤ 180 := by norm_num
  · norm_num

private lemma mollKernel_hasDerivAt (x : ℝ) :
    HasDerivAt mollKernel (mollKernelDeriv x) x := by
  let p : ℝ → ℝ := fun y => 30 * y ^ 2 * (1 + y) ^ 2
  let p' : ℝ → ℝ := fun y => 60 * y * (1 + y) * (1 + 2 * y)
  have hp : ∀ y : ℝ, HasDerivAt p (p' y) y := by
    intro y
    have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y)
    have h2 : HasDerivAt (fun z : ℝ => (1 + z) ^ 2) (2 * (1 + y)) y := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 y := (hasDerivAt_id y).const_add 1
      have hmul2 : HasDerivAt (fun z : ℝ => (1 + z) * (1 + z)) (2 * (1 + y)) y :=
        (hlin.mul hlin).congr_deriv (by ring)
      simpa only [sq] using hmul2
    have hmul := (h1.const_mul 30).mul h2
    refine hmul.congr_deriv ?_
    dsimp [p']
    ring
  by_cases hx1 : x < -1
  · have hev : mollKernel =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx1] with y hy
      exact mollKernel_eq_zero_of_lt hy
    have hzero : mollKernelDeriv x = 0 := by
      unfold mollKernelDeriv
      split_ifs with h
      · linarith [h.1]
      · rfl
    rw [hzero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hx2 : 0 < x
    · have hev : mollKernel =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hx2] with y hy
        exact mollKernel_eq_zero_of_gt hy
      have hzero : mollKernelDeriv x = 0 := by
        unfold mollKernelDeriv
        split_ifs with h
        · linarith [h.2]
        · rfl
      rw [hzero]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · have hle0 : x ≤ 0 := not_lt.mp hx2
      have hge1 : -1 ≤ x := not_lt.mp hx1
      by_cases hx_neg1 : x = -1
      · subst hx_neg1
        have hp0 : p' (-1) = 0 := by dsimp [p']; ring
        have hderiv0 : mollKernelDeriv (-1) = 0 := by
          unfold mollKernelDeriv
          split_ifs <;> ring
        rw [hderiv0, hasDerivAt_iff_tendsto_slope]
        have hleft : Tendsto (slope mollKernel (-1)) (𝓝[<] (-1)) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hym : mollKernel y = 0 := mollKernel_eq_zero_of_lt hy
          have h1m : mollKernel (-1) = 0 := mollKernel_eq_zero_of_le_neg_one le_rfl
          simp [slope_def_field, hym, h1m]
        have hright : Tendsto (slope mollKernel (-1)) (𝓝[>] (-1)) (𝓝 0) := by
          have hp_right : Tendsto (slope p (-1)) (𝓝[>] (-1)) (𝓝 (p' (-1))) :=
            (hp (-1)).tendsto_slope.mono_left (nhdsWithin_mono (-1) fun _ hz => ne_of_gt hz)
          rw [hp0] at hp_right
          refine hp_right.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)] with y hy
          have hm_y : mollKernel y = p y := by
            unfold mollKernel
            split_ifs with h
            · rfl
            · exact absurd ⟨hy.1.le, hy.2.le⟩ h
          have hm_1 : mollKernel (-1) = p (-1) := by
            unfold mollKernel
            split_ifs with h
            · rfl
            · exact absurd ⟨le_rfl, by norm_num⟩ h
          simp [slope_def_field, hm_y, hm_1]
        rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
        exact ⟨hleft, hright⟩
      · by_cases hx0 : x = 0
        · subst hx0
          have hp0 : p' 0 = 0 := by dsimp [p']; ring
          have hderiv0 : mollKernelDeriv 0 = 0 := by
            unfold mollKernelDeriv
            split_ifs <;> ring
          rw [hderiv0, hasDerivAt_iff_tendsto_slope]
          have hright : Tendsto (slope mollKernel 0) (𝓝[>] 0) (𝓝 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with y hy
            have hym : mollKernel y = 0 := mollKernel_eq_zero_of_gt hy
            have h0m : mollKernel 0 = 0 := mollKernel_eq_zero_of_nonneg le_rfl
            simp [slope_def_field, hym, h0m]
          have hleft : Tendsto (slope mollKernel 0) (𝓝[<] 0) (𝓝 0) := by
            have hp_left : Tendsto (slope p 0) (𝓝[<] 0) (𝓝 (p' 0)) :=
              (hp 0).tendsto_slope.mono_left (nhdsWithin_mono 0 fun _ hz => ne_of_lt hz)
            rw [hp0] at hp_left
            refine hp_left.congr' ?_
            filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with y hy
            have hm_y : mollKernel y = p y := by
              unfold mollKernel
              split_ifs with h
              · rfl
              · exact absurd ⟨hy.1.le, hy.2.le⟩ h
            have hm_0 : mollKernel 0 = p 0 := by
              unfold mollKernel
              split_ifs with h
              · rfl
              · exact absurd ⟨by norm_num, le_rfl⟩ h
            simp [slope_def_field, hm_y, hm_0]
          rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
          exact ⟨hleft, hright⟩
        · have hx_lt0 : x < 0 := lt_of_le_of_ne hle0 hx0
          have hx_gt1 : -1 < x := lt_of_le_of_ne hge1 (Ne.symm hx_neg1)
          have hev : mollKernel =ᶠ[𝓝 x] p := by
            filter_upwards [Ioo_mem_nhds hx_gt1 hx_lt0] with y hy
            unfold mollKernel
            split_ifs with h
            · rfl
            · exact absurd ⟨hy.1.le, hy.2.le⟩ h
          have hderiv : mollKernelDeriv x = p' x := by
            unfold mollKernelDeriv
            split_ifs with h
            · rfl
            · exact absurd ⟨hge1, hle0⟩ h
          rw [hderiv]
          exact (hp x).congr_of_eventuallyEq hev

private lemma mollKernel_continuous : Continuous mollKernel :=
  continuous_iff_continuousAt.mpr fun x => (mollKernel_hasDerivAt x).continuousAt

private lemma mollKernel_integral_eq_one : ∫ x in (-1 : ℝ)..0, mollKernel x = 1 := by
  let F : ℝ → ℝ := fun x => 10 * x ^ 3 + 15 * x ^ 4 + 6 * x ^ 5
  have hF : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt F (mollKernel x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hF' : HasDerivAt F (30 * x ^ 2 * (1 + x) ^ 2) x := by
      have h1 : HasDerivAt (fun z : ℝ => 10 * z ^ 3) (10 * (3 * x ^ 2)) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul 10
      have h2 : HasDerivAt (fun z : ℝ => 15 * z ^ 4) (15 * (4 * x ^ 3)) x := by
        simpa using (hasDerivAt_pow 4 x).const_mul 15
      have h3 : HasDerivAt (fun z : ℝ => 6 * z ^ 5) (6 * (5 * x ^ 4)) x := by
        simpa using (hasDerivAt_pow 5 x).const_mul 6
      exact ((h1.add h2).add h3).congr_deriv (by ring)
    have hm : mollKernel x = 30 * x ^ 2 * (1 + x) ^ 2 := by
      unfold mollKernel
      split_ifs with h
      · rfl
      · exact absurd hx h
    rw [hm]
    exact hF'
  have hint : IntervalIntegrable mollKernel volume (-1) 0 :=
    mollKernel_continuous.intervalIntegrable (-1) 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F]
  norm_num

private def mollKernelEps (ε x : ℝ) : ℝ :=
  ε⁻¹ * mollKernel (x / ε)

private def mollKernelEpsDeriv (ε x : ℝ) : ℝ :=
  ε⁻¹ * ε⁻¹ * mollKernelDeriv (x / ε)

private lemma mollKernelEps_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ mollKernelEps ε x :=
  mul_nonneg (inv_nonneg.mpr hε.le) (mollKernel_nonneg _)

private lemma mollKernelEps_eq_zero_of_gt {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    mollKernelEps ε x = 0 := by
  unfold mollKernelEps
  rw [mollKernel_eq_zero_of_nonneg (div_nonneg hx hε.le), mul_zero]

private lemma mollKernelEps_eq_zero_of_le {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ -ε) :
    mollKernelEps ε x = 0 := by
  unfold mollKernelEps
  have hdiv : x / ε ≤ -1 := by
    rw [div_le_iff₀ hε]
    linarith
  rw [mollKernel_eq_zero_of_le_neg_one hdiv, mul_zero]

private lemma mollKernelEps_hasDerivAt {ε : ℝ} (_hε : 0 < ε) (x : ℝ) :
    HasDerivAt (mollKernelEps ε) (mollKernelEpsDeriv ε x) x := by
  have hdiv : HasDerivAt (fun y : ℝ => y / ε) (ε⁻¹) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ε⁻¹
  have hcomp := (mollKernel_hasDerivAt (x / ε)).comp x hdiv
  have hmul := hcomp.const_mul ε⁻¹
  refine hmul.congr_deriv ?_
  dsimp [mollKernelEpsDeriv]
  ring

private lemma mollKernelEps_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (mollKernelEps ε) :=
  continuous_iff_continuousAt.mpr fun x => (mollKernelEps_hasDerivAt hε x).continuousAt

private lemma mollKernelEps_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    mollKernelEps ε x ≤ 30 * ε⁻¹ := by
  unfold mollKernelEps
  nlinarith [mollKernel_le (x / ε), inv_nonneg.mpr hε.le]

private lemma mollKernelEpsDeriv_abs_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |mollKernelEpsDeriv ε x| ≤ 180 * ε⁻¹ * ε⁻¹ := by
  unfold mollKernelEpsDeriv
  have hinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
  rw [abs_mul, abs_mul, abs_of_nonneg hinv]
  nlinarith [mollKernelDeriv_abs_le (x / ε)]

private lemma setIntegral_congr_subset_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {s t : Set ℝ} (hst : s ⊆ t) (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : ℝ → E} (hzero : ∀ x ∈ t, x ∉ s → f x = 0) :
    ∫ x in s, f x = ∫ x in t, f x := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  congr 1
  ext x
  by_cases hxt : x ∈ t
  · by_cases hxs : x ∈ s
    · simp [hxt, hxs]
    · simp [hxt, hxs, hzero x hxt hxs]
  · have hxs : x ∉ s := fun h => hxt (hst h)
    simp [hxt, hxs]

private lemma mollKernelEps_integral_Icc_eq_one {a b ε t : ℝ} (hε : 0 < ε)
    (ht1 : a ≤ t) (ht2 : t + ε ≤ b) :
    ∫ s in Set.Icc a b, mollKernelEps ε (t - s) = 1 := by
  have hsub : Set.Icc t (t + ε) ⊆ Set.Icc a b :=
    fun s hs => ⟨le_trans ht1 hs.1, le_trans hs.2 ht2⟩
  have hzero : ∀ s ∈ Set.Icc a b, s ∉ Set.Icc t (t + ε) → mollKernelEps ε (t - s) = 0 := by
    intro s _ hs
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · exact mollKernelEps_eq_zero_of_gt hε (by linarith)
    · exact mollKernelEps_eq_zero_of_le hε (by linarith)
  rw [← setIntegral_congr_subset_zero hsub measurableSet_Icc measurableSet_Icc hzero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hsub_int := intervalIntegral.integral_comp_sub_left (fun x => mollKernelEps ε x) t
    (a := t) (b := t + ε)
  have h1 : t - (t + ε) = -ε := by ring
  have h2 : t - t = 0 := by ring
  rw [h1, h2] at hsub_int
  rw [hsub_int]
  unfold mollKernelEps
  rw [intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_div (fun x => mollKernel x)
    (a := -ε) (b := 0) hε.ne'
  have h3 : -ε / ε = -1 := by field_simp [hε.ne']
  have h4 : (0 : ℝ) / ε = 0 := zero_div ε
  rw [h3, h4, mollKernel_integral_eq_one, smul_eq_mul, mul_one] at hcomp
  rw [hcomp]
  field_simp [hε.ne']

private lemma mollKernelEps_integral_Icc_le_one {a b ε t : ℝ} (hε : 0 < ε) :
    ∫ s in Set.Icc a b, mollKernelEps ε (t - s) ≤ 1 := by
  by_cases hab : b < a
  · rw [Set.Icc_eq_empty_of_lt hab, setIntegral_empty]
    norm_num
  · have hcont : ContinuousOn (fun s => mollKernelEps ε (t - s))
        (Set.Icc (min a t) (max b (t + ε))) :=
      ((mollKernelEps_continuous hε).comp (continuous_const.sub continuous_id)).continuousOn
    have hint : IntegrableOn (fun s => mollKernelEps ε (t - s))
        (Set.Icc (min a t) (max b (t + ε))) := hcont.integrableOn_Icc
    have hmono : ∫ s in Set.Icc a b, mollKernelEps ε (t - s) ≤
        ∫ s in Set.Icc (min a t) (max b (t + ε)), mollKernelEps ε (t - s) := by
      refine setIntegral_mono_set hint (ae_of_all _ fun s => mollKernelEps_nonneg hε _)
        (Eventually.of_forall fun s hs => ⟨le_trans (min_le_left _ _) hs.1,
          le_trans hs.2 (le_max_left _ _)⟩)
    have heq1 : ∫ s in Set.Icc (min a t) (max b (t + ε)), mollKernelEps ε (t - s) = 1 :=
      mollKernelEps_integral_Icc_eq_one hε (min_le_right _ _) (le_max_right _ _)
    linarith

private lemma mollKernelEps_integral_left_le_one {a b ε s : ℝ} (hε : 0 < ε) :
    ∫ t in Set.Icc a b, mollKernelEps ε (t - s) ≤ 1 := by
  by_cases hab : b < a
  · rw [Set.Icc_eq_empty_of_lt hab, setIntegral_empty]
    norm_num
  · have hcont : ContinuousOn (fun t => mollKernelEps ε (t - s))
        (Set.Icc (min a (s - ε)) (max b s)) :=
      ((mollKernelEps_continuous hε).comp (continuous_id.sub continuous_const)).continuousOn
    have hint : IntegrableOn (fun t => mollKernelEps ε (t - s))
        (Set.Icc (min a (s - ε)) (max b s)) := hcont.integrableOn_Icc
    have hmono : ∫ t in Set.Icc a b, mollKernelEps ε (t - s) ≤
        ∫ t in Set.Icc (min a (s - ε)) (max b s), mollKernelEps ε (t - s) := by
      refine setIntegral_mono_set hint (ae_of_all _ fun t => mollKernelEps_nonneg hε _)
        (Eventually.of_forall fun t ht => ⟨le_trans (min_le_left _ _) ht.1,
          le_trans ht.2 (le_max_left _ _)⟩)
    have hsub_eq : ∫ t in Set.Icc (min a (s - ε)) (max b s), mollKernelEps ε (t - s) = 1 := by
      have hsub : Set.Icc (s - ε) s ⊆ Set.Icc (min a (s - ε)) (max b s) := fun t ht =>
        ⟨le_trans (min_le_right _ _) ht.1, le_trans ht.2 (le_max_right _ _)⟩
      have hzero : ∀ t ∈ Set.Icc (min a (s - ε)) (max b s),
          t ∉ Set.Icc (s - ε) s → mollKernelEps ε (t - s) = 0 := by
        intro t _ ht
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · exact mollKernelEps_eq_zero_of_le hε (by linarith)
        · exact mollKernelEps_eq_zero_of_gt hε (by linarith)
      rw [← setIntegral_congr_subset_zero hsub measurableSet_Icc measurableSet_Icc hzero]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have hsub_int := intervalIntegral.integral_comp_sub_right (fun x => mollKernelEps ε x) s
        (a := s - ε) (b := s)
      have h1 : s - ε - s = -ε := by ring
      have h2 : s - s = 0 := by ring
      rw [h1, h2] at hsub_int
      rw [hsub_int]
      unfold mollKernelEps
      rw [intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_div (fun x => mollKernel x)
        (a := -ε) (b := 0) hε.ne'
      have h3 : -ε / ε = -1 := by field_simp [hε.ne']
      have h4 : (0 : ℝ) / ε = 0 := zero_div ε
      rw [h3, h4, mollKernel_integral_eq_one, smul_eq_mul, mul_one] at hcomp
      rw [hcomp]
      field_simp [hε.ne']
    linarith

private def mollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b ε : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  ∫ s in Set.Icc a b, mollKernelEps ε (t - s) • g s

private lemma integrableOn_of_sq_integrable {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hg_sq : IntegrableOn (fun s => ‖g s‖ ^ 2) (Set.Icc a b)) :
    IntegrableOn g (Set.Icc a b) := by
  have hdom : IntegrableOn (fun s => (1 : ℝ) + ‖g s‖ ^ 2) (Set.Icc a b) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hg_sq
  refine hdom.mono' hg_meas (ae_of_all _ fun s => ?_)
  nlinarith [sq_nonneg (‖g s‖ - 1), norm_nonneg (g s)]

private lemma mollify_continuousLinearMap_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) {a b ε : ℝ} (hε : 0 < ε) {g : ℝ → E}
    (hg : IntegrableOn g (Set.Icc a b)) (t : ℝ) :
    T (mollify a b ε g t) = mollify a b ε (T ∘ g) t := by
  unfold mollify
  have hcont : Continuous (fun s => mollKernelEps ε (t - s)) :=
    (mollKernelEps_continuous hε).comp (continuous_const.sub continuous_id)
  have hint : IntegrableOn (fun s => mollKernelEps ε (t - s) • g s) (Set.Icc a b) := by
    refine (hg.norm.const_mul (30 * ε⁻¹)).mono' ?_ ?_
    · exact hcont.aestronglyMeasurable.smul hg.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      rw [norm_smul, Real.norm_of_nonneg (mollKernelEps_nonneg hε _)]
      exact mul_le_mul_of_nonneg_right (mollKernelEps_le hε _) (norm_nonneg _)
  rw [← T.integral_comp_comm hint]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  simp [Function.comp_apply, map_smul]

private lemma mollify_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b ε : ℝ} (hε : 0 < ε) {g : ℝ → E} (hg : IntegrableOn g (Set.Icc a b)) (t₀ : ℝ) :
    HasDerivAt (mollify a b ε g)
      (∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t₀ - s) • g s) t₀ := by
  let μ := volume.restrict (Set.Icc a b)
  let F : ℝ → ℝ → E := fun t s => mollKernelEps ε (t - s) • g s
  let F' : ℝ → ℝ → E := fun t s => mollKernelEpsDeriv ε (t - s) • g s
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ := fun t =>
    (((mollKernelEps_continuous hε).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).smul hg.aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ := by
    refine (hg.norm.const_mul (30 * ε⁻¹)).mono' (hF_meas t₀) (ae_of_all _ fun s => ?_)
    rw [norm_smul, Real.norm_of_nonneg (mollKernelEps_nonneg hε _)]
    exact mul_le_mul_of_nonneg_right (mollKernelEps_le hε _) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
    have hmeas_deriv : Measurable (fun s => mollKernelEpsDeriv ε (t₀ - s)) := by
      unfold mollKernelEpsDeriv mollKernelDeriv
      refine Measurable.const_mul ?_ _
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_le measurable_const
          (measurable_const.sub measurable_id |>.div_const ε)).inter
          (measurableSet_le (measurable_const.sub measurable_id |>.div_const ε) measurable_const)
      · fun_prop
    exact hmeas_deriv.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂μ, ∀ t ∈ (Set.univ : Set ℝ),
      ‖F' t s‖ ≤ (180 * ε⁻¹ * ε⁻¹) * ‖g s‖ := by
    refine ae_of_all _ fun s t _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mollKernelEpsDeriv_abs_le hε _) (norm_nonneg _)
  have bound_int : Integrable (fun s => (180 * ε⁻¹ * ε⁻¹) * ‖g s‖) μ :=
    hg.norm.const_mul _
  have h_diff : ∀ᵐ s ∂μ, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (fun r => F r s) (F' t s) t := by
    refine ae_of_all _ fun s t _ => ?_
    have hk : HasDerivAt (fun r => mollKernelEps ε (r - s)) (mollKernelEpsDeriv ε (t - s)) t := by
      have hsub : HasDerivAt (fun r => r - s) 1 t := (hasDerivAt_id t).sub_const s
      simpa [Function.comp_def] using (mollKernelEps_hasDerivAt hε (t - s)).comp t hsub
    exact hk.smul_const (g s)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound bound_int h_diff).2

private lemma mollify_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b ε : ℝ} (hε : 0 < ε) {g : ℝ → E} (hg : IntegrableOn g (Set.Icc a b)) :
    Continuous (mollify a b ε g) :=
  continuous_iff_continuousAt.mpr fun t => (mollify_hasDerivAt hε hg t).continuousAt

private lemma mollify_l2_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b b' ε : ℝ} (hε : 0 < ε) (_hab : a ≤ b) (_hb' : b' ≤ b) {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hg_sq : IntegrableOn (fun s => ‖g s‖ ^ 2) (Set.Icc a b)) :
    ∫ t in Set.Icc a b', ‖mollify a b ε g t‖ ^ 2 ≤ ∫ s in Set.Icc a b, ‖g s‖ ^ 2 := by
  by_cases hab' : b' < a
  · rw [Set.Icc_eq_empty_of_lt hab', setIntegral_empty]
    exact setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hg_int : IntegrableOn g (Set.Icc a b) := integrableOn_of_sq_integrable hg_meas hg_sq
  have hpoint : ∀ t : ℝ, ‖mollify a b ε g t‖ ^ 2 ≤
      ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * ‖g s‖ ^ 2 := by
    intro t
    have hnorm : ‖mollify a b ε g t‖ ≤ ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * ‖g s‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (mollKernelEps_nonneg hε _)]
    have hker_cont : Continuous (fun s => mollKernelEps ε (t - s)) :=
      (mollKernelEps_continuous hε).comp (continuous_const.sub continuous_id)
    have hker_int : IntegrableOn (fun s => mollKernelEps ε (t - s)) (Set.Icc a b) :=
      hker_cont.continuousOn.integrableOn_Icc
    have hprod_int : IntegrableOn (fun s => mollKernelEps ε (t - s) * ‖g s‖) (Set.Icc a b) := by
      refine (hg_int.norm.const_mul (30 * ε⁻¹)).mono' ?_ ?_
      · exact hker_int.aestronglyMeasurable.mul hg_meas.norm
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
        rw [Real.norm_of_nonneg (mul_nonneg (mollKernelEps_nonneg hε _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (mollKernelEps_le hε _) (norm_nonneg _)
    have hsq_int : IntegrableOn (fun s => mollKernelEps ε (t - s) * ‖g s‖ ^ 2) (Set.Icc a b) := by
      refine (hg_sq.const_mul (30 * ε⁻¹)).mono' ?_ ?_
      · exact hker_int.aestronglyMeasurable.mul (hg_meas.norm.pow 2)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
        rw [Real.norm_of_nonneg (mul_nonneg (mollKernelEps_nonneg hε _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (mollKernelEps_le hε _) (sq_nonneg _)
    set I0 : ℝ := ∫ s in Set.Icc a b, mollKernelEps ε (t - s)
    set I1 : ℝ := ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * ‖g s‖
    set I2 : ℝ := ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * ‖g s‖ ^ 2
    have hI0_le : I0 ≤ 1 := mollKernelEps_integral_Icc_le_one hε
    have hI0_nn : 0 ≤ I0 :=
      setIntegral_nonneg measurableSet_Icc fun s _ => mollKernelEps_nonneg hε _
    have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Icc fun s _ =>
      mul_nonneg (mollKernelEps_nonneg hε _) (norm_nonneg _)
    have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Icc fun s _ =>
      mul_nonneg (mollKernelEps_nonneg hε _) (sq_nonneg _)
    have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * I0 - 2 * c * I1 + I2 := by
      intro c
      have h0 : 0 ≤ ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * (c - ‖g s‖) ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun s _ =>
          mul_nonneg (mollKernelEps_nonneg hε _) (sq_nonneg _)
      have hexp : ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * (c - ‖g s‖) ^ 2 =
          c ^ 2 * I0 - 2 * c * I1 + I2 := by
        have heq : (fun s => mollKernelEps ε (t - s) * (c - ‖g s‖) ^ 2) =
            (fun s => (c ^ 2 * mollKernelEps ε (t - s) -
              2 * c * (mollKernelEps ε (t - s) * ‖g s‖)) +
              mollKernelEps ε (t - s) * ‖g s‖ ^ 2) := by
          ext s; ring
        rw [heq]
        rw [integral_add (f := fun s => c ^ 2 * mollKernelEps ε (t - s) -
              2 * c * (mollKernelEps ε (t - s) * ‖g s‖))
            (g := fun s => mollKernelEps ε (t - s) * ‖g s‖ ^ 2)
            ((hker_int.const_mul (c ^ 2)).sub (hprod_int.const_mul (2 * c))) hsq_int,
          integral_sub (f := fun s => c ^ 2 * mollKernelEps ε (t - s))
            (g := fun s => 2 * c * (mollKernelEps ε (t - s) * ‖g s‖))
            (hker_int.const_mul (c ^ 2)) (hprod_int.const_mul (2 * c)),
          integral_const_mul, integral_const_mul]
      linarith
    have hI1_sq : I1 ^ 2 ≤ I0 * I2 := by
      by_cases hI0 : I0 = 0
      · have hzero : I1 = 0 := by
          by_contra hne
          have hpos : 0 < I1 := lt_of_le_of_ne hI1_nn (Ne.symm hne)
          have hbad := hquad ((I2 + 1) / (2 * I1))
          rw [hI0, mul_zero, zero_sub] at hbad
          have hmul : 2 * ((I2 + 1) / (2 * I1)) * I1 = I2 + 1 := by field_simp [hpos.ne']
          linarith
        rw [hzero, hI0, zero_mul, sq, zero_mul]
      · have hI0_pos : 0 < I0 := lt_of_le_of_ne hI0_nn (Ne.symm hI0)
        have hdisc := hquad (I1 / I0)
        have hsimp : (I1 / I0) ^ 2 * I0 - 2 * (I1 / I0) * I1 + I2 = I2 - I1 ^ 2 / I0 := by
          field_simp [hI0_pos.ne']
          ring
        rw [hsimp] at hdisc
        have hdiv : I1 ^ 2 / I0 ≤ I2 := by linarith
        exact (div_le_iff₀ hI0_pos).mp hdiv |>.trans_eq (mul_comm _ _)
    have hnorm_sq : ‖mollify a b ε g t‖ ^ 2 ≤ I1 ^ 2 := by
      nlinarith [norm_nonneg (mollify a b ε g t)]
    exact hnorm_sq.trans (hI1_sq.trans (by nlinarith))
  have hmoll_int : IntegrableOn (fun t => ‖mollify a b ε g t‖ ^ 2) (Set.Icc a b') :=
    (((mollify_continuous hε hg_int).norm.pow 2).continuousOn).integrableOn_Icc
  have hprod_meas : AEStronglyMeasurable
      (Function.uncurry fun t s => mollKernelEps ε (t - s) * ‖g s‖ ^ 2)
      ((volume.restrict (Set.Icc a b')).prod (volume.restrict (Set.Icc a b))) := by
    have hk_cont : Continuous (fun p : ℝ × ℝ => mollKernelEps ε (p.1 - p.2)) :=
      (mollKernelEps_continuous hε).comp (continuous_fst.sub continuous_snd)
    have hg_meas2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ‖g p.2‖ ^ 2)
        ((volume.restrict (Set.Icc a b')).prod (volume.restrict (Set.Icc a b))) :=
      (hg_meas.norm.pow 2).comp_snd
    exact hk_cont.aestronglyMeasurable.mul hg_meas2
  have hprod_int : Integrable (Function.uncurry fun t s => mollKernelEps ε (t - s) * ‖g s‖ ^ 2)
      ((volume.restrict (Set.Icc a b')).prod (volume.restrict (Set.Icc a b))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (30 * ε⁻¹) * ‖g p.2‖ ^ 2)
        ((volume.restrict (Set.Icc a b')).prod (volume.restrict (Set.Icc a b))) := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b')) := ⟨by simp⟩
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Icc a b')) :=
        integrable_const 1
      have h2 : Integrable (fun s : ℝ => (30 * ε⁻¹) * ‖g s‖ ^ 2) (volume.restrict (Set.Icc a b)) :=
        hg_sq.const_mul (30 * ε⁻¹)
      exact (h1.mul_prod h2).congr (ae_of_all _ fun p => by simp)
    refine hdom.mono' hprod_meas (ae_of_all _ fun p => ?_)
    rw [Function.uncurry_apply_pair,
      Real.norm_of_nonneg (mul_nonneg (mollKernelEps_nonneg hε _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (mollKernelEps_le hε _) (sq_nonneg _)
  have hright_int : IntegrableOn (fun t => ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * ‖g s‖ ^ 2)
      (Set.Icc a b') :=
    hprod_int.integral_prod_left
  have h1 : ∫ t in Set.Icc a b', ‖mollify a b ε g t‖ ^ 2 ≤
      ∫ t in Set.Icc a b', ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * ‖g s‖ ^ 2 :=
    setIntegral_mono_on hmoll_int hright_int measurableSet_Icc fun t _ => hpoint t
  have h2 : (∫ t in Set.Icc a b', ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * ‖g s‖ ^ 2) =
      ∫ s in Set.Icc a b, ∫ t in Set.Icc a b', mollKernelEps ε (t - s) * ‖g s‖ ^ 2 :=
    integral_integral_swap hprod_int
  have h3 : (∫ s in Set.Icc a b, ∫ t in Set.Icc a b', mollKernelEps ε (t - s) * ‖g s‖ ^ 2) ≤
      ∫ s in Set.Icc a b, ‖g s‖ ^ 2 := by
    have hleft_int :
        IntegrableOn (fun s => ∫ t in Set.Icc a b', mollKernelEps ε (t - s) * ‖g s‖ ^ 2)
          (Set.Icc a b) := hprod_int.integral_prod_right
    refine setIntegral_mono_on hleft_int hg_sq measurableSet_Icc fun s _ => ?_
    rw [integral_mul_const]
    exact mul_le_of_le_one_left (sq_nonneg _) (mollKernelEps_integral_left_le_one hε)
  exact h1.trans (h2.le.trans h3)

private lemma mollify_tendsto_l2_of_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b ε₀ : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b - ε₀) {c : ℝ → E} (hc : Continuous c) :
    Tendsto (fun ε => ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hcomp : IsCompact (Set.Icc a b) := isCompact_Icc
  have huc : UniformContinuousOn c (Set.Icc a b) :=
    hcomp.uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  set δ0 : ℝ := Real.sqrt ((η / 2) / max (b - a) 1)
  have hδ0_pos : 0 < δ0 :=
    Real.sqrt_pos.mpr (div_pos (half_pos hη) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
  obtain ⟨δ, hδ_pos, hδ⟩ := huc δ0 hδ0_pos
  have hmem : Set.Ioo 0 (min ε₀ δ) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min hε₀ hδ_pos)
  filter_upwards [hmem] with ε hε_mem
  have hε_pos : 0 < ε := hε_mem.1
  have hε_le0 : ε ≤ ε₀ := hε_mem.2.le.trans (min_le_left _ _)
  have hε_ltδ : ε < δ := hε_mem.2.trans_le (min_le_right _ _)
  have hpoint : ∀ t ∈ Set.Icc a (b - ε₀),
      ‖mollify a b ε c t - c t‖ ^ 2 ≤ (η / 2) / max (b - a) 1 := by
    intro t ht
    have ht_b : t + ε ≤ b := by linarith [ht.2, hε_le0]
    have hint1 : ∫ s in Set.Icc a b, mollKernelEps ε (t - s) = 1 :=
      mollKernelEps_integral_Icc_eq_one hε_pos ht.1 ht_b
    have hct : c t = ∫ s in Set.Icc a b, mollKernelEps ε (t - s) • c t := by
      rw [integral_smul_const, hint1, one_smul]
    have hker_cont : Continuous (fun s => mollKernelEps ε (t - s)) :=
      (mollKernelEps_continuous hε_pos).comp (continuous_const.sub continuous_id)
    have hc_int : IntegrableOn (fun s => mollKernelEps ε (t - s) • c s) (Set.Icc a b) :=
      (hker_cont.smul hc).continuousOn.integrableOn_Icc
    have hct_int : IntegrableOn (fun s => mollKernelEps ε (t - s) • c t) (Set.Icc a b) :=
      (hker_cont.smul continuous_const).continuousOn.integrableOn_Icc
    have hdiff : mollify a b ε c t - c t =
        ∫ s in Set.Icc a b, mollKernelEps ε (t - s) • (c s - c t) := by
      rw [mollify]
      nth_rw 1 [hct]
      rw [← integral_sub hc_int hct_int]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      rw [smul_sub]
    have hsub_zero : ∀ s ∈ Set.Icc a b, s ∉ Set.Icc t (t + ε) →
        ‖mollKernelEps ε (t - s) • (c s - c t)‖ = 0 := by
      intro s _ hs
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with hs | hs
      · rw [mollKernelEps_eq_zero_of_gt hε_pos (by linarith), zero_smul, norm_zero]
      · rw [mollKernelEps_eq_zero_of_le hε_pos (by linarith), zero_smul, norm_zero]
    have hnorm_le : ‖mollify a b ε c t - c t‖ ≤
        ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * δ0 := by
      rw [hdiff]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hsub_norm_int : IntegrableOn (fun s => ‖mollKernelEps ε (t - s) • (c s - c t)‖)
          (Set.Icc a b) :=
        ((hker_cont.smul (hc.sub continuous_const)).norm).continuousOn.integrableOn_Icc
      refine setIntegral_mono_on hsub_norm_int ?_ measurableSet_Icc fun s hs => ?_
      · exact (hker_cont.mul_const δ0).continuousOn.integrableOn_Icc
      · by_cases hst : s ∈ Set.Icc t (t + ε)
        · have hs_dist : dist s t < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hst.1])]
            linarith [hst.2]
          have hct_mem : t ∈ Set.Icc a b := ⟨ht.1, by linarith [ht.2, hε₀]⟩
          have hcs_lt : ‖c s - c t‖ < δ0 := by
            simpa [dist_eq_norm] using hδ s hs t hct_mem hs_dist
          rw [norm_smul, Real.norm_of_nonneg (mollKernelEps_nonneg hε_pos _)]
          exact mul_le_mul_of_nonneg_left hcs_lt.le (mollKernelEps_nonneg hε_pos _)
        · rw [hsub_zero s hs hst]
          exact mul_nonneg (mollKernelEps_nonneg hε_pos _) hδ0_pos.le
    rw [integral_mul_const, hint1, one_mul] at hnorm_le
    have hsq : ‖mollify a b ε c t - c t‖ ^ 2 ≤ δ0 ^ 2 := by
      nlinarith [norm_nonneg (mollify a b ε c t - c t), hδ0_pos]
    have hδ0_sq : δ0 ^ 2 = (η / 2) / max (b - a) 1 :=
      Real.sq_sqrt (div_pos (half_pos hη) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).le
    linarith
  have hbound_int : ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2 ≤
      ∫ _ in Set.Icc a (b - ε₀), ((η / 2) / max (b - a) 1) := by
    have hc_int : IntegrableOn c (Set.Icc a b) := hc.continuousOn.integrableOn_Icc
    have hm_cont : ContinuousOn (fun t => ‖mollify a b ε c t - c t‖ ^ 2) (Set.Icc a (b - ε₀)) :=
      (((mollify_continuous hε_pos hc_int).sub hc).norm.pow 2).continuousOn
    exact setIntegral_mono_on hm_cont.integrableOn_Icc
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpoint
  have hconst_int : ∫ _ in Set.Icc a (b - ε₀), ((η / 2) / max (b - a) 1) ≤
      (b - a) * ((η / 2) / max (b - a) 1) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (half_pos hη).le (by positivity))
  have hnonneg : 0 ≤ ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hfinal : ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2 < η := by
    have hmax : (b - a) / max (b - a) 1 ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
      exact le_max_left _ _
    have hmul_le : (b - a) * ((η / 2) / max (b - a) 1) ≤ η / 2 := by
      have : (b - a) * ((η / 2) / max (b - a) 1) = ((b - a) / max (b - a) 1) * (η / 2) := by ring
      rw [this]
      nlinarith
    linarith
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hfinal

private lemma mollify_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b ε : ℝ} (hε : 0 < ε) {g₁ g₂ : ℝ → E}
    (hg₁ : IntegrableOn g₁ (Set.Icc a b)) (hg₂ : IntegrableOn g₂ (Set.Icc a b)) (t : ℝ) :
    mollify a b ε (fun s => g₁ s - g₂ s) t = mollify a b ε g₁ t - mollify a b ε g₂ t := by
  unfold mollify
  have hker : Continuous (fun s => mollKernelEps ε (t - s)) :=
    (mollKernelEps_continuous hε).comp (continuous_const.sub continuous_id)
  have h1 : IntegrableOn (fun s => mollKernelEps ε (t - s) • g₁ s) (Set.Icc a b) := by
    refine (hg₁.norm.const_mul (30 * ε⁻¹)).mono'
      (hker.aestronglyMeasurable.smul hg₁.aestronglyMeasurable) (ae_of_all _ fun s => ?_)
    rw [norm_smul, Real.norm_of_nonneg (mollKernelEps_nonneg hε _)]
    exact mul_le_mul_of_nonneg_right (mollKernelEps_le hε _) (norm_nonneg _)
  have h2 : IntegrableOn (fun s => mollKernelEps ε (t - s) • g₂ s) (Set.Icc a b) := by
    refine (hg₂.norm.const_mul (30 * ε⁻¹)).mono'
      (hker.aestronglyMeasurable.smul hg₂.aestronglyMeasurable) (ae_of_all _ fun s => ?_)
    rw [norm_smul, Real.norm_of_nonneg (mollKernelEps_nonneg hε _)]
    exact mul_le_mul_of_nonneg_right (mollKernelEps_le hε _) (norm_nonneg _)
  rw [← integral_sub h1 h2]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  rw [smul_sub]

private lemma mollify_tendsto_l2 {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b ε₀ : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b - ε₀) {g : ℝ → E}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hg_sq : IntegrableOn (fun s => ‖g s‖ ^ 2) (Set.Icc a b)) :
    Tendsto (fun ε => ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε g t - g t‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hab' : a ≤ b := by linarith
  have hg_int : IntegrableOn g (Set.Icc a b) := integrableOn_of_sq_integrable hg_meas hg_sq
  have hmem_lp : MemLp ((Set.Icc a b).indicator g) (ENNReal.ofReal 2) volume := by
    have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
    rw [h2eq, memLp_two_iff_integrable_sq_norm
      ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hg_meas)]
    have heq : (fun s => ‖(Set.Icc a b).indicator g s‖ ^ 2) =
        (Set.Icc a b).indicator (fun s => ‖g s‖ ^ 2) := by
      ext s
      by_cases hs : s ∈ Set.Icc a b <;> simp [hs]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact hg_sq
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ : ℝ := η / 9
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨c, _, hc_le, hc_cont, hc_mem⟩ :=
    hmem_lp.exists_hasCompactSupport_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2) hδ_pos
  have hc_int : IntegrableOn c (Set.Icc a b) := hc_cont.continuousOn.integrableOn_Icc
  have hc_sq : IntegrableOn (fun s => ‖c s‖ ^ 2) (Set.Icc a b) :=
    ((hc_cont.norm.pow 2).continuousOn).integrableOn_Icc
  have hgc_meas : AEStronglyMeasurable (fun s => g s - c s) (volume.restrict (Set.Icc a b)) :=
    hg_meas.sub hc_cont.aestronglyMeasurable
  have hgc_sq_int : IntegrableOn (fun s => ‖g s - c s‖ ^ 2) (Set.Icc a b) := by
    have hdom : IntegrableOn (fun s => 2 * (‖g s‖ ^ 2 + ‖c s‖ ^ 2)) (Set.Icc a b) :=
      (hg_sq.add hc_sq).const_mul 2
    refine hdom.mono' (hgc_meas.norm.pow 2) (ae_of_all _ fun s => ?_)
    have htr : ‖g s - c s‖ ≤ ‖g s‖ + ‖c s‖ := norm_sub_le _ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (g s), norm_nonneg (c s), norm_nonneg (g s - c s),
      sq_nonneg (‖g s‖ - ‖c s‖)]
  have hgc_sq_le : ∫ s in Set.Icc a b, ‖g s - c s‖ ^ 2 ≤ δ := by
    have hsub_lp : MemLp ((Set.Icc a b).indicator g - c) 2 volume := by
      have h2eq : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
      simpa only [h2eq] using hmem_lp.sub hc_mem
    have hint_all : Integrable (fun s => ‖((Set.Icc a b).indicator g - c) s‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm hsub_lp.aestronglyMeasurable).mp hsub_lp
    have hset_le : ∫ s in Set.Icc a b, ‖((Set.Icc a b).indicator g - c) s‖ ^ 2 ≤
        ∫ s, ‖((Set.Icc a b).indicator g - c) s‖ ^ 2 :=
      setIntegral_le_integral hint_all (ae_of_all _ fun s => by positivity)
    have heq : ∫ s in Set.Icc a b, ‖g s - c s‖ ^ 2 =
        ∫ s in Set.Icc a b, ‖((Set.Icc a b).indicator g - c) s‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      simp [hs]
    rw [heq]
    exact hset_le.trans (by simpa using hc_le)
  have hc_tend := mollify_tendsto_l2_of_continuous hε₀ hab hc_cont
  rw [Metric.tendsto_nhds] at hc_tend
  have hmem := hc_tend δ hδ_pos
  filter_upwards [hmem, self_mem_nhdsWithin] with ε hε_dist hε_pos
  have hε_pos' : 0 < ε := hε_pos
  have hm_c_nonneg : 0 ≤ ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hm_c_lt : ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2 < δ := by
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg hm_c_nonneg] at hε_dist
    exact hε_dist
  have hcontr : ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε (fun s => g s - c s) t‖ ^ 2 ≤
      ∫ s in Set.Icc a b, ‖g s - c s‖ ^ 2 :=
    mollify_l2_contraction hε_pos' hab' (by linarith) hgc_meas hgc_sq_int
  have hsub_le : ∫ t in Set.Icc a (b - ε₀), ‖c t - g t‖ ^ 2 ≤
      ∫ s in Set.Icc a b, ‖g s - c s‖ ^ 2 := by
    have heq : (fun t => ‖c t - g t‖ ^ 2) = (fun t => ‖g t - c t‖ ^ 2) := by
      ext t; rw [norm_sub_rev]
    rw [heq]
    exact setIntegral_mono_set hgc_sq_int (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall fun t ht => ⟨ht.1, by linarith [ht.2, hε₀]⟩)
  have htri_int : ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε g t - g t‖ ^ 2 ≤
      3 * ((∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε (fun s => g s - c s) t‖ ^ 2) +
        (∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2) +
        (∫ t in Set.Icc a (b - ε₀), ‖c t - g t‖ ^ 2)) := by
    have h1 : IntegrableOn (fun t => ‖mollify a b ε g t - g t‖ ^ 2) (Set.Icc a (b - ε₀)) := by
      have hm_cont : ContinuousOn (fun t => ‖mollify a b ε g t‖ ^ 2) (Set.Icc a (b - ε₀)) :=
        (((mollify_continuous hε_pos' hg_int).norm.pow 2)).continuousOn
      have hg_sub : IntegrableOn (fun t => ‖g t‖ ^ 2) (Set.Icc a (b - ε₀)) :=
        hg_sq.mono_set (fun t ht => ⟨ht.1, by linarith [ht.2, hε₀]⟩)
      have hdom : IntegrableOn (fun t => 2 * (‖mollify a b ε g t‖ ^ 2 + ‖g t‖ ^ 2))
          (Set.Icc a (b - ε₀)) := (hm_cont.integrableOn_Icc.add hg_sub).const_mul 2
      have hsub_icc : Set.Icc a (b - ε₀) ⊆ Set.Icc a b :=
        fun t ht => ⟨ht.1, by linarith [ht.2, hε₀]⟩
      have hm_meas : AEStronglyMeasurable (fun t => mollify a b ε g t - g t)
          (volume.restrict (Set.Icc a (b - ε₀))) :=
        (mollify_continuous hε_pos' hg_int).aestronglyMeasurable.sub
          (hg_meas.mono_measure (Measure.restrict_mono hsub_icc le_rfl))
      refine hdom.mono' (hm_meas.norm.pow 2) (ae_of_all _ fun t => ?_)
      have htr : ‖mollify a b ε g t - g t‖ ≤ ‖mollify a b ε g t‖ + ‖g t‖ := norm_sub_le _ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (mollify a b ε g t), norm_nonneg (g t),
        norm_nonneg (mollify a b ε g t - g t), sq_nonneg (‖mollify a b ε g t‖ - ‖g t‖)]
    have hA : IntegrableOn (fun t => ‖mollify a b ε (fun s => g s - c s) t‖ ^ 2)
        (Set.Icc a (b - ε₀)) := by
      have hgc_int := integrableOn_of_sq_integrable hgc_meas hgc_sq_int
      exact (((mollify_continuous hε_pos' hgc_int).norm.pow 2).continuousOn).integrableOn_Icc
    have hB : IntegrableOn (fun t => ‖mollify a b ε c t - c t‖ ^ 2) (Set.Icc a (b - ε₀)) :=
      (((mollify_continuous hε_pos' hc_int).sub hc_cont).norm.pow 2).continuousOn.integrableOn_Icc
    have hC : IntegrableOn (fun t => ‖c t - g t‖ ^ 2) (Set.Icc a (b - ε₀)) := by
      have heq : (fun t => ‖c t - g t‖ ^ 2) = (fun t => ‖g t - c t‖ ^ 2) := by
        ext t; rw [norm_sub_rev]
      rw [heq]
      exact hgc_sq_int.mono_set (fun t ht => ⟨ht.1, by linarith [ht.2, hε₀]⟩)
    have hAB : IntegrableOn (fun t => ‖mollify a b ε (fun s => g s - c s) t‖ ^ 2 +
        ‖mollify a b ε c t - c t‖ ^ 2) (Set.Icc a (b - ε₀)) := hA.add hB
    have hsum : ∫ t in Set.Icc a (b - ε₀),
        3 * (‖mollify a b ε (fun s => g s - c s) t‖ ^ 2 + ‖mollify a b ε c t - c t‖ ^ 2 +
          ‖c t - g t‖ ^ 2) =
        3 * ((∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε (fun s => g s - c s) t‖ ^ 2) +
          (∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2) +
          (∫ t in Set.Icc a (b - ε₀), ‖c t - g t‖ ^ 2)) := by
      rw [integral_const_mul]
      congr 1
      rw [integral_add hAB hC,
        integral_add (f := fun t => ‖mollify a b ε (fun s => g s - c s) t‖ ^ 2)
          (g := fun t => ‖mollify a b ε c t - c t‖ ^ 2) hA hB]
    rw [← hsum]
    refine setIntegral_mono_on h1 (((hA.add hB).add hC).const_mul 3) measurableSet_Icc
      fun t _ => ?_
    have hsplit : mollify a b ε g t - g t =
        mollify a b ε (fun s => g s - c s) t + (mollify a b ε c t - c t) + (c t - g t) := by
      rw [mollify_sub hε_pos' hg_int hc_int]
      abel
    have hnorm3 : ‖mollify a b ε g t - g t‖ ≤
        ‖mollify a b ε (fun s => g s - c s) t‖ + ‖mollify a b ε c t - c t‖ + ‖c t - g t‖ := by
      rw [hsplit]
      calc ‖mollify a b ε (fun s => g s - c s) t + (mollify a b ε c t - c t) + (c t - g t)‖
          ≤ ‖mollify a b ε (fun s => g s - c s) t + (mollify a b ε c t - c t)‖ + ‖c t - g t‖ :=
            norm_add_le _ _
        _ ≤ ‖mollify a b ε (fun s => g s - c s) t‖ + ‖mollify a b ε c t - c t‖ + ‖c t - g t‖ := by
            gcongr
            exact norm_add_le _ _
    have hx_nn : 0 ≤ ‖mollify a b ε (fun s => g s - c s) t‖ := norm_nonneg _
    have hy_nn : 0 ≤ ‖mollify a b ε c t - c t‖ := norm_nonneg _
    have hz_nn : 0 ≤ ‖c t - g t‖ := norm_nonneg _
    have hsq3 : (‖mollify a b ε (fun s => g s - c s) t‖ + ‖mollify a b ε c t - c t‖ +
        ‖c t - g t‖) ^ 2 ≤
        3 * (‖mollify a b ε (fun s => g s - c s) t‖ ^ 2 + ‖mollify a b ε c t - c t‖ ^ 2 +
          ‖c t - g t‖ ^ 2) := by
      nlinarith [sq_nonneg (‖mollify a b ε (fun s => g s - c s) t‖ - ‖mollify a b ε c t - c t‖),
        sq_nonneg (‖mollify a b ε (fun s => g s - c s) t‖ - ‖c t - g t‖),
        sq_nonneg (‖mollify a b ε c t - c t‖ - ‖c t - g t‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm3 2).trans hsq3
  have hnonneg : 0 ≤ ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε g t - g t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  have hsum_lt : 3 * ((∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε (fun s => g s - c s) t‖ ^ 2) +
      (∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε c t - c t‖ ^ 2) +
      (∫ t in Set.Icc a (b - ε₀), ‖c t - g t‖ ^ 2)) < η := by
    have hA_le : ∫ t in Set.Icc a (b - ε₀), ‖mollify a b ε (fun s => g s - c s) t‖ ^ 2 ≤ δ :=
      hcontr.trans hgc_sq_le
    have hC_le : ∫ t in Set.Icc a (b - ε₀), ‖c t - g t‖ ^ 2 ≤ δ :=
      hsub_le.trans hgc_sq_le
    dsimp [δ] at hA_le hC_le hm_c_lt ⊢
    linarith
  exact htri_int.trans_lt hsum_lt

private lemma mollify_tendsto_pointwise_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b ε₀ : ℝ} (hε₀ : 0 < ε₀) {uH : ℝ → E} (huH : ContinuousOn uH (Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a (b - ε₀)) :
    Tendsto (fun ε => mollify a b ε uH t) (𝓝[>] 0) (𝓝 (uH t)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have htu : t ∈ Set.Icc a b := ⟨ht.1, by linarith [ht.2]⟩
  have hcw : ContinuousWithinAt uH (Set.Icc a b) t := huH t htu
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ_pos, hδ⟩ := hcw (η / 2) (half_pos hη)
  have hmin_pos : 0 < min ε₀ (δ / 2) := lt_min hε₀ (half_pos hδ_pos)
  filter_upwards [Ioo_mem_nhdsGT hmin_pos] with ε hε_mem
  have hε_pos : 0 < ε := hε_mem.1
  have hε_le0 : ε ≤ ε₀ := hε_mem.2.le.trans (min_le_left _ _)
  have hε_ltδ : ε < δ := by linarith [hε_mem.2, min_le_right ε₀ (δ / 2)]
  have ht_b : t + ε ≤ b := by linarith [ht.2, hε_le0]
  have hint1 : ∫ s in Set.Icc a b, mollKernelEps ε (t - s) = 1 :=
    mollKernelEps_integral_Icc_eq_one hε_pos ht.1 ht_b
  have hker : ContinuousOn (fun s => mollKernelEps ε (t - s)) (Set.Icc a b) :=
    ((mollKernelEps_continuous hε_pos).comp (continuous_const.sub continuous_id)).continuousOn
  have hu_int : IntegrableOn (fun s => mollKernelEps ε (t - s) • uH s) (Set.Icc a b) :=
    (hker.smul huH).integrableOn_Icc
  have hut_int : IntegrableOn (fun s => mollKernelEps ε (t - s) • uH t) (Set.Icc a b) :=
    (hker.smul continuousOn_const).integrableOn_Icc
  have hut : uH t = ∫ s in Set.Icc a b, mollKernelEps ε (t - s) • uH t := by
    rw [integral_smul_const, hint1, one_smul]
  have hdiff : mollify a b ε uH t - uH t =
      ∫ s in Set.Icc a b, mollKernelEps ε (t - s) • (uH s - uH t) := by
    rw [mollify]
    nth_rw 1 [hut]
    rw [← integral_sub hu_int hut_int]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    rw [smul_sub]
  have hnorm : ‖mollify a b ε uH t - uH t‖ ≤
      ∫ s in Set.Icc a b, mollKernelEps ε (t - s) * (η / 2) := by
    rw [hdiff]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hsub_norm : IntegrableOn (fun s => ‖mollKernelEps ε (t - s) • (uH s - uH t)‖)
        (Set.Icc a b) :=
      ((hker.smul (huH.sub continuousOn_const)).norm).integrableOn_Icc
    refine setIntegral_mono_on hsub_norm ?_ measurableSet_Icc fun s hs => ?_
    · exact (hker.mul_const (η / 2)).integrableOn_Icc
    · by_cases hst : s ∈ Set.Icc t (t + ε)
      · have hs_dist : dist s t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hst.1])]
          linarith [hst.2]
        have hlt := hδ hs hs_dist
        rw [dist_eq_norm] at hlt
        rw [norm_smul, Real.norm_of_nonneg (mollKernelEps_nonneg hε_pos _)]
        exact mul_le_mul_of_nonneg_left hlt.le (mollKernelEps_nonneg hε_pos _)
      · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hst
        rcases hst with hst | hst
        · rw [mollKernelEps_eq_zero_of_gt hε_pos (by linarith), zero_smul, norm_zero, zero_mul]
        · rw [mollKernelEps_eq_zero_of_le hε_pos (by linarith), zero_smul, norm_zero, zero_mul]
  rw [integral_mul_const, hint1, one_mul] at hnorm
  rw [dist_eq_norm]
  linarith

private lemma mollify_hilbertDual_eq_of_ae {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) {a b ε₀ ε : ℝ} (_hε₀ : 0 < ε₀) (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀)
    {u : ℝ → V} {u' : ℝ → (V →L[ℝ] ℝ)} (c : V → ℝ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)))
    (hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b))
    (hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)))
    (hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b))
    (hweak : ∀ v : V, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      inner ℝ (ι (u s)) (ι v) = c v + ∫ τ in a..s, u' τ v)
    {t : ℝ} (ht : t ∈ Set.Icc a (b - ε₀)) :
    hilbertDual ι (∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) • u s) =
      mollify a b ε u' t := by
  have hab : a ≤ b := by linarith [ht.1, ht.2]
  have hu_int : IntegrableOn u (Set.Icc a b) := integrableOn_of_sq_integrable hu_meas hu_sq
  have hu'_int : IntegrableOn u' (Set.Icc a b) := integrableOn_of_sq_integrable hu'_meas hu'_sq
  ext v
  simp only [hilbertDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hderiv_meas : Measurable (fun s => mollKernelEpsDeriv ε (t - s)) := by
    unfold mollKernelEpsDeriv mollKernelDeriv
    refine Measurable.const_mul ?_ _
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_le measurable_const
        (measurable_const.sub measurable_id |>.div_const ε)).inter
        (measurableSet_le (measurable_const.sub measurable_id |>.div_const ε) measurable_const)
    · fun_prop
  have hint_u : IntegrableOn (fun s => mollKernelEpsDeriv ε (t - s) • u s) (Set.Icc a b) := by
    refine (hu_int.norm.const_mul (180 * ε⁻¹ * ε⁻¹)).mono'
      (hderiv_meas.aestronglyMeasurable.smul hu_meas) (ae_of_all _ fun s => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mollKernelEpsDeriv_abs_le hε_pos _) (norm_nonneg _)
  let evH : V →L[ℝ] ℝ := (innerSL ℝ (ι v)).comp ι
  have hevH : ∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) * inner ℝ (ι v) (ι (u s)) =
      evH (∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) • u s) := by
    rw [← evH.integral_comp_comm hint_u]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    change mollKernelEpsDeriv ε (t - s) * inner ℝ (ι v) (ι (u s)) =
      evH (mollKernelEpsDeriv ε (t - s) • u s)
    rw [map_smul, smul_eq_mul]
    rfl
  rw [real_inner_comm,
    show inner ℝ (ι v) (ι (∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) • u s)) =
      evH (∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) • u s) from rfl,
    ← hevH]
  let g : ℝ → ℝ := fun s => u' s v
  have hg_icc : IntegrableOn g (Set.Icc a b) := by
    let evV : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    exact evV.integrable_comp hu'_int
  have hae_inner : (fun s => mollKernelEpsDeriv ε (t - s) * inner ℝ (ι v) (ι (u s))) =ᵐ[
      volume.restrict (Set.Icc a b)]
      (fun s => mollKernelEpsDeriv ε (t - s) * (c v + ∫ τ in a..s, g τ)) := by
    filter_upwards [hweak v] with s hs
    have hcomm := real_inner_comm (ι v) (ι (u s))
    rw [← hcomm]
    dsimp [g]
    exact congrArg _ hs
  rw [integral_congr_ae hae_inner]
  let φ : ℝ → ℝ := fun s => mollKernelEps ε (t - s)
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (-mollKernelEpsDeriv ε (t - s)) s := by
    intro s
    have hsub : HasDerivAt (fun r : ℝ => t - r) (-1) s := (hasDerivAt_id s).const_sub t
    have hcomp := (mollKernelEps_hasDerivAt hε_pos (t - s)).comp s hsub
    simpa [φ, Function.comp_def] using hcomp
  have hφ_a : φ a = 0 := mollKernelEps_eq_zero_of_gt hε_pos (by linarith [ht.1])
  have hφ_b : φ b = 0 := mollKernelEps_eq_zero_of_le hε_pos (by linarith [ht.2, hε_le])
  have hderiv_int : ∀ c₁ d₁ : ℝ, c₁ ≤ d₁ →
      IntervalIntegrable (fun s => mollKernelEpsDeriv ε (t - s)) volume c₁ d₁ := by
    intro c₁ d₁ hcd
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc c₁ d₁) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    refine (hc.const_mul (180 * ε⁻¹ * ε⁻¹)).mono'
      hderiv_meas.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs, mul_one]
    exact mollKernelEpsDeriv_abs_le hε_pos _
  have hderiv_sub : ∀ c₁ d₁ : ℝ, c₁ ≤ d₁ →
      ∫ s in c₁..d₁, mollKernelEpsDeriv ε (t - s) = φ c₁ - φ d₁ := by
    intro c₁ d₁ hcd
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hφ_deriv s) (hderiv_int c₁ d₁ hcd).neg
    rw [intervalIntegral.integral_neg] at h1
    linarith
  have hderiv_icc : IntegrableOn (fun s => mollKernelEpsDeriv ε (t - s)) (Set.Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hderiv_int a b hab)
  have hconst_zero :
      ∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) * c v = 0 := by
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      hderiv_sub a b hab, hφ_a, hφ_b, sub_self, zero_mul]
  have hW_int1 : IntegrableOn (fun s => mollKernelEpsDeriv ε (t - s) * c v)
      (Set.Icc a b) := hderiv_icc.mul_const _
  -- Fubini on `Icc a b × Icc a b` for `F(s, τ) = if τ ≤ s then φ'(s) * g τ else 0`
  let F : ℝ → ℝ → ℝ := fun s τ => if τ ≤ s then mollKernelEpsDeriv ε (t - s) * g τ else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) := by
    have hle_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hk_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => mollKernelEpsDeriv ε (t - p.1))
        ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) :=
      hderiv_meas.aestronglyMeasurable.comp_fst
    have hg_meas2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2)
        ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) :=
      hg_icc.aestronglyMeasurable.comp_snd
    exact (hk_meas.mul hg_meas2).indicator hle_meas |>.congr (ae_of_all _ fun p => by
      dsimp [Function.uncurry, F]
      by_cases h : p.2 ≤ p.1
      · simp [h]
      · simp [h])
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) := by
    have hdom : Integrable (fun p : ℝ × ℝ => (180 * ε⁻¹ * ε⁻¹) * ‖g p.2‖)
        ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))) := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a b)) := ⟨by simp⟩
      have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Icc a b)) :=
        integrable_const 1
      have h2 : Integrable (fun τ : ℝ => (180 * ε⁻¹ * ε⁻¹) * ‖g τ‖)
          (volume.restrict (Set.Icc a b)) := hg_icc.norm.const_mul (180 * ε⁻¹ * ε⁻¹)
      exact (h1.mul_prod h2).congr (ae_of_all _ fun p => by simp)
    refine hdom.mono' hF_meas (ae_of_all _ fun p => ?_)
    dsimp [Function.uncurry, F]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (mollKernelEpsDeriv_abs_le hε_pos _) (abs_nonneg _)
    · rw [abs_zero]
      positivity
  have hW_int2 : IntegrableOn (fun s => mollKernelEpsDeriv ε (t - s) * ∫ τ in a..s, g τ)
      (Set.Icc a b) := by
    have hprod_l : IntegrableOn (fun s => ∫ τ in Set.Icc a b, F s τ) (Set.Icc a b) :=
      hF_int.integral_prod_left
    refine hprod_l.congr_fun (fun s hs => ?_) measurableSet_Icc
    dsimp only
    rw [intervalIntegral.integral_of_le hs.1, ← integral_const_mul]
    have hsub_set : Set.Ioc a s ⊆ Set.Icc a b := fun τ hτ => ⟨hτ.1.le, le_trans hτ.2 hs.2⟩
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ τ ∂volume, τ ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with τ hτa
    by_cases hτ : τ ∈ Set.Icc a b
    · by_cases hτs : τ ≤ s
      · have hmem : τ ∈ Set.Ioc a s := ⟨lt_of_le_of_ne hτ.1 hτa.symm, hτs⟩
        simp [F, hτ, hτs, hmem]
      · have hnot : τ ∉ Set.Ioc a s := fun h => hτs h.2
        simp [F, hτ, hτs, hnot]
    · have hnot : τ ∉ Set.Ioc a s := fun h => hτ (hsub_set h)
      simp [F, hτ, hnot]
  have hsplit : ∫ s in Set.Icc a b,
      mollKernelEpsDeriv ε (t - s) * (c v + ∫ τ in a..s, g τ) =
      (∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) * c v) +
        ∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) * ∫ τ in a..s, g τ := by
    have heq : (fun s => mollKernelEpsDeriv ε (t - s) *
        (c v + ∫ τ in a..s, g τ)) =
        (fun s => mollKernelEpsDeriv ε (t - s) * c v +
          mollKernelEpsDeriv ε (t - s) * ∫ τ in a..s, g τ) := by
      ext s; ring
    rw [heq]
    exact integral_add hW_int1 hW_int2
  rw [hsplit, hconst_zero, zero_add]
  have hleft_eq : ∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) * ∫ τ in a..s, g τ =
      ∫ s in Set.Icc a b, ∫ τ in Set.Icc a b, F s τ := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [intervalIntegral.integral_of_le hs.1, ← integral_const_mul]
    have hsub_set : Set.Ioc a s ⊆ Set.Icc a b := fun τ hτ => ⟨hτ.1.le, le_trans hτ.2 hs.2⟩
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ τ ∂volume, τ ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with τ hτa
    by_cases hτ : τ ∈ Set.Icc a b
    · by_cases hτs : τ ≤ s
      · have hmem : τ ∈ Set.Ioc a s := ⟨lt_of_le_of_ne hτ.1 hτa.symm, hτs⟩
        simp [F, hτ, hτs, hmem]
      · have hnot : τ ∉ Set.Ioc a s := fun h => hτs h.2
        simp [F, hτ, hτs, hnot]
    · have hnot : τ ∉ Set.Ioc a s := fun h => hτ (hsub_set h)
      simp [F, hτ, hnot]
  rw [hleft_eq, integral_integral_swap hF_int]
  have hright_eq : ∫ τ in Set.Icc a b, ∫ s in Set.Icc a b, F s τ =
      ∫ τ in Set.Icc a b, φ τ * g τ := by
    refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
    have hsub_set : Set.Icc τ b ⊆ Set.Icc a b := fun s hs => ⟨le_trans hτ.1 hs.1, hs.2⟩
    have hzero : ∀ s ∈ Set.Icc a b, s ∉ Set.Icc τ b → F s τ = 0 := by
      intro s hs hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · dsimp [F]
        split_ifs with h
        · linarith
        · rfl
      · exact absurd hs.2 (not_le.mpr hgt)
    rw [← setIntegral_congr_subset_zero hsub_set measurableSet_Icc measurableSet_Icc hzero]
    have heq_in : ∫ s in Set.Icc τ b, F s τ =
        (∫ s in Set.Icc τ b, mollKernelEpsDeriv ε (t - s)) * g τ := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      dsimp [F]
      split_ifs with h
      · rfl
      · exact absurd hs.1 h
    rw [heq_in, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.2,
      hderiv_sub τ b hτ.2, hφ_b, sub_zero]
  rw [hright_eq]
  -- Now compare with `(mollify a b ε u' t) v`
  let evV : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hmoll_eq : (mollify a b ε u' t) v = mollify a b ε g t := by
    change evV (mollify a b ε u' t) = mollify a b ε (evV ∘ u') t
    exact mollify_continuousLinearMap_comp evV hε_pos hu'_int t
  rw [hmoll_eq, mollify]
  refine setIntegral_congr_fun measurableSet_Icc fun τ _ => ?_
  simp [φ, g, smul_eq_mul]

private lemma mollify_hilbertDual_eq {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) {a b ε₀ ε : ℝ} (hε₀ : 0 < ε₀) (hε_pos : 0 < ε) (hε_le : ε ≤ ε₀)
    {uH : ℝ → H} {u : ℝ → V} {u' : ℝ → (V →L[ℝ] ℝ)}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)))
    (hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b))
    (huH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), uH s = ι (u s))
    (hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)))
    (hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b))
    (hweak : ∀ (v : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (uH t₂) (ι v) - inner ℝ (uH t₁) (ι v) = ∫ s in t₁..t₂, u' s v)
    {t : ℝ} (ht : t ∈ Set.Icc a (b - ε₀)) :
    hilbertDual ι (∫ s in Set.Icc a b, mollKernelEpsDeriv ε (t - s) • u s) =
      mollify a b ε u' t := by
  have hab : a ≤ b := by linarith [ht.1, ht.2]
  refine mollify_hilbertDual_eq_of_ae ι hε₀ hε_pos hε_le (fun v => inner ℝ (uH a) (ι v))
    hu_meas hu_sq hu'_meas hu'_sq (fun v => ?_) ht
  filter_upwards [huH_ae, ae_restrict_mem measurableSet_Icc] with s hs_eq hs_icc
  rw [← hs_eq]
  have hw := hweak v a s (left_mem_Icc.mpr hab) hs_icc
  linarith

/-! ### Section 2: Weak product rule and Part 1 (weak a priori energy estimate) -/

private lemma integral_mul_le_sqrt_mul_sqrt {s : Set ℝ} (hs : MeasurableSet s)
    {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict s))
    (hg_meas : AEStronglyMeasurable g (volume.restrict s))
    (hf2 : IntegrableOn (fun x => f x ^ 2) s)
    (hg2 : IntegrableOn (fun x => g x ^ 2) s) :
    ∫ x in s, |f x| * |g x| ≤
      Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ x in s, g x ^ 2) := by
  set IF : ℝ := ∫ x in s, f x ^ 2
  set IG : ℝ := ∫ x in s, g x ^ 2
  set IM : ℝ := ∫ x in s, |f x| * |g x|
  have hIF_nn : 0 ≤ IF := setIntegral_nonneg hs fun _ _ => sq_nonneg _
  have hIG_nn : 0 ≤ IG := setIntegral_nonneg hs fun _ _ => sq_nonneg _
  have hIM_nn : 0 ≤ IM := setIntegral_nonneg hs fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hfg_int : IntegrableOn (fun x => |f x| * |g x|) s := by
    have hdom : IntegrableOn (fun x => f x ^ 2 + g x ^ 2) s := hf2.add hg2
    refine hdom.mono' (hf_meas.norm.mul hg_meas.norm) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  have hsq : ∀ t : ℝ, 0 ≤ t ^ 2 * IF - 2 * t * IM + IG := by
    intro t
    have hint : 0 ≤ ∫ x in s, (t * |f x| - |g x|) ^ 2 :=
      setIntegral_nonneg hs fun _ _ => sq_nonneg _
    have hfun : (fun x => (t * |f x| - |g x|) ^ 2) =
        (fun x => (t ^ 2 * f x ^ 2 - 2 * t * (|f x| * |g x|)) + g x ^ 2) := by
      ext x
      rw [sub_sq, mul_pow, sq_abs, sq_abs]
      ring
    have hexp : ∫ x in s, (t * |f x| - |g x|) ^ 2 = t ^ 2 * IF - 2 * t * IM + IG := by
      rw [hfun, integral_add (f := fun x => t ^ 2 * f x ^ 2 - 2 * t * (|f x| * |g x|))
          (g := fun x => g x ^ 2) ((hf2.const_mul (t ^ 2)).sub (hfg_int.const_mul (2 * t))) hg2,
        integral_sub (f := fun x => t ^ 2 * f x ^ 2) (g := fun x => 2 * t * (|f x| * |g x|))
          (hf2.const_mul (t ^ 2)) (hfg_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  by_cases hIF0 : IF = 0
  · have h0 : ∀ t : ℝ, 2 * t * IM ≤ IG := by
      intro t; have := hsq t; rw [hIF0, mul_zero, zero_sub] at this; linarith
    have hzero : IM = 0 := by
      by_contra hne
      have hpos : 0 < IM := lt_of_le_of_ne hIM_nn (Ne.symm hne)
      have hbad := h0 ((IG + 1) / (2 * IM))
      have hmul : 2 * ((IG + 1) / (2 * IM)) * IM = IG + 1 := by field_simp [hpos.ne']
      linarith
    rw [hzero, hIF0, Real.sqrt_zero, zero_mul]
  · have hIF_pos : 0 < IF := lt_of_le_of_ne hIF_nn (Ne.symm hIF0)
    have hdisc := hsq (IM / IF)
    have hsimp : (IM / IF) ^ 2 * IF - 2 * (IM / IF) * IM + IG = IG - IM ^ 2 / IF := by
      field_simp [hIF_pos.ne']
      ring
    rw [hsimp] at hdisc
    have hdiv : IM ^ 2 / IF ≤ IG := by linarith
    have hsq_le : IM ^ 2 ≤ IF * IG := by
      have hstep := mul_le_mul_of_nonneg_right hdiv hIF_pos.le
      rw [div_mul_cancel₀ _ hIF_pos.ne'] at hstep
      linarith
    rw [← Real.sqrt_mul hIF_nn]
    exact Real.le_sqrt_of_sq_le hsq_le

private lemma dual_apply_integrableOn {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} {u' : ℝ → (V →L[ℝ] ℝ)} {v : ℝ → V}
    (hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)))
    (hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc a b)))
    (hv_sq : IntegrableOn (fun s => ‖v s‖ ^ 2) (Set.Icc a b)) :
    IntegrableOn (fun s => u' s (v s)) (Set.Icc a b) := by
  have hmeas : AEStronglyMeasurable (fun s => u' s (v s)) (volume.restrict (Set.Icc a b)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hu'_meas.prodMk hv_meas)
  have hdom : IntegrableOn (fun s => ‖u' s‖ ^ 2 + ‖v s‖ ^ 2) (Set.Icc a b) :=
    hu'_sq.add hv_sq
  refine hdom.mono' hmeas (ae_of_all _ fun s => ?_)
  have h1 : |u' s (v s)| ≤ ‖u' s‖ * ‖v s‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (u' s) (v s)
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (‖u' s‖ - ‖v s‖)]

private lemma weak_dual_pairing_tendsto {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {a b ε₀ : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b - ε₀)
    {u' : ℝ → (V →L[ℝ] ℝ)} {v : ℝ → V}
    (hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)))
    (hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc a b)))
    (hv_sq : IntegrableOn (fun s => ‖v s‖ ^ 2) (Set.Icc a b))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a (b - ε₀)) (ht₂ : t₂ ∈ Set.Icc a (b - ε₀)) :
    Tendsto (fun ε => ∫ s in t₁..t₂, mollify a b ε u' s (mollify a b ε v s))
      (𝓝[>] 0) (𝓝 (∫ s in t₁..t₂, u' s (v s))) := by
  wlog ht12 : t₁ ≤ t₂ generalizing t₁ t₂ with h
  · have h1 := h ht₂ ht₁ (le_of_not_ge ht12)
    have h2 := h1.neg
    convert h2 using 1
    · ext ε; rw [intervalIntegral.integral_symm]
    · rw [intervalIntegral.integral_symm]
  have hab' : a ≤ b := by linarith
  have hu'_int : IntegrableOn u' (Set.Icc a b) := integrableOn_of_sq_integrable hu'_meas hu'_sq
  have hv_int : IntegrableOn v (Set.Icc a b) := integrableOn_of_sq_integrable hv_meas hv_sq
  have huv_icc : IntegrableOn (fun s => u' s (v s)) (Set.Icc a b) :=
    dual_apply_integrableOn hu'_meas hu'_sq hv_meas hv_sq
  have hsub_icc : Set.Icc t₁ t₂ ⊆ Set.Icc a (b - ε₀) :=
    fun s hs => ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht₂.2⟩
  have hsub_ab : Set.Icc a (b - ε₀) ⊆ Set.Icc a b :=
    fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have h_tend_u' : Tendsto (fun ε => ∫ s in Set.Icc a (b - ε₀), ‖mollify a b ε u' s - u' s‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := mollify_tendsto_l2 hε₀ hab hu'_meas hu'_sq
  have h_tend_v : Tendsto (fun ε => ∫ s in Set.Icc a (b - ε₀), ‖mollify a b ε v s - v s‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := mollify_tendsto_l2 hε₀ hab hv_meas hv_sq
  let Au' : ℝ := Real.sqrt (∫ s in Set.Icc a b, ‖u' s‖ ^ 2)
  let Bv : ℝ := Real.sqrt (∫ s in Set.Icc a b, ‖v s‖ ^ 2)
  let bound : ℝ → ℝ := fun ε =>
    Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖mollify a b ε u' s - u' s‖ ^ 2) * Bv +
      Au' * Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖mollify a b ε v s - v s‖ ^ 2)
  have hbound_tend : Tendsto bound (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε => Real.sqrt (∫ s in Set.Icc a (b - ε₀),
        ‖mollify a b ε u' s - u' s‖ ^ 2) * Bv) (𝓝[>] 0) (𝓝 (Real.sqrt 0 * Bv)) :=
      ((Real.continuous_sqrt.tendsto 0).comp h_tend_u').mul_const Bv
    have h2 : Tendsto (fun ε => Au' * Real.sqrt (∫ s in Set.Icc a (b - ε₀),
        ‖mollify a b ε v s - v s‖ ^ 2)) (𝓝[>] 0) (𝓝 (Au' * Real.sqrt 0)) :=
      (((Real.continuous_sqrt.tendsto 0).comp h_tend_v).const_mul Au')
    simpa [bound] using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound_tend
  filter_upwards [self_mem_nhdsWithin] with ε hε_pos
  have hε : 0 < ε := hε_pos
  let u'ε := mollify a b ε u'
  let vε := mollify a b ε v
  have huv_eps_cont : Continuous (fun s => u'ε s (vε s)) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((mollify_continuous hε hu'_int).prodMk (mollify_continuous hε hv_int))
  have huv_t12 : IntervalIntegrable (fun s => u' s (v s)) volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht12).mpr
      (huv_icc.mono_set (fun s hs => hsub_ab (hsub_icc hs)))
  have hdiff_int : IntervalIntegrable (fun s => u'ε s (vε s) - u' s (v s)) volume t₁ t₂ :=
    (huv_eps_cont.intervalIntegrable t₁ t₂).sub huv_t12
  rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub (huv_eps_cont.intervalIntegrable t₁ t₂)
    huv_t12]
  have h_abs_le : |∫ s in t₁..t₂, (u'ε s (vε s) - u' s (v s))| ≤
      ∫ s in Set.Icc a (b - ε₀), (‖u'ε s - u' s‖ * ‖vε s‖ + ‖u' s‖ * ‖vε s - v s‖) := by
    have h1 : |∫ s in t₁..t₂, (u'ε s (vε s) - u' s (v s))| ≤
        ∫ s in t₁..t₂, |u'ε s (vε s) - u' s (v s)| :=
      intervalIntegral.abs_integral_le_integral_abs ht12
    nth_rw 2 [intervalIntegral.integral_of_le ht12] at h1
    rw [← integral_Icc_eq_integral_Ioc] at h1
    have hu'_diff_meas : AEStronglyMeasurable (fun s => u'ε s - u' s)
        (volume.restrict (Set.Icc a (b - ε₀))) :=
      (mollify_continuous hε hu'_int).aestronglyMeasurable.sub
        (hu'_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl))
    have hv_diff_meas : AEStronglyMeasurable (fun s => vε s - v s)
        (volume.restrict (Set.Icc a (b - ε₀))) :=
      (mollify_continuous hε hv_int).aestronglyMeasurable.sub
        (hv_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl))
    have hvε_meas : AEStronglyMeasurable vε (volume.restrict (Set.Icc a (b - ε₀))) :=
      (mollify_continuous hε hv_int).aestronglyMeasurable
    have hu'_sub_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a (b - ε₀))) :=
      hu'_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl)
    have hA_int : IntegrableOn (fun s => ‖u'ε s - u' s‖ * ‖vε s‖) (Set.Icc a (b - ε₀)) := by
      have hdom : IntegrableOn (fun s => 2 * (‖u'ε s‖ ^ 2 + ‖u' s‖ ^ 2) + ‖vε s‖ ^ 2)
          (Set.Icc a (b - ε₀)) := by
        have h1' : IntegrableOn (fun s => ‖u'ε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
          (((mollify_continuous hε hu'_int).norm.pow 2).continuousOn).integrableOn_Icc
        have h2' : IntegrableOn (fun s => ‖vε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
          (((mollify_continuous hε hv_int).norm.pow 2).continuousOn).integrableOn_Icc
        exact ((h1'.add (hu'_sq.mono_set hsub_ab)).const_mul 2).add h2'
      refine hdom.mono' (hu'_diff_meas.norm.mul hvε_meas.norm) (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have htr : ‖u'ε s - u' s‖ ≤ ‖u'ε s‖ + ‖u' s‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (u'ε s), norm_nonneg (u' s), norm_nonneg (u'ε s - u' s),
        norm_nonneg (vε s), sq_nonneg (‖u'ε s - u' s‖ - ‖vε s‖),
        sq_nonneg (‖u'ε s‖ - ‖u' s‖)]
    have hB_int : IntegrableOn (fun s => ‖u' s‖ * ‖vε s - v s‖) (Set.Icc a (b - ε₀)) := by
      have hdom : IntegrableOn (fun s => ‖u' s‖ ^ 2 + 2 * (‖vε s‖ ^ 2 + ‖v s‖ ^ 2))
          (Set.Icc a (b - ε₀)) := by
        have h2' : IntegrableOn (fun s => ‖vε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
          (((mollify_continuous hε hv_int).norm.pow 2).continuousOn).integrableOn_Icc
        exact (hu'_sq.mono_set hsub_ab).add ((h2'.add (hv_sq.mono_set hsub_ab)).const_mul 2)
      refine hdom.mono' (hu'_sub_meas.norm.mul hv_diff_meas.norm) (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have htr : ‖vε s - v s‖ ≤ ‖vε s‖ + ‖v s‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (vε s), norm_nonneg (v s), norm_nonneg (vε s - v s),
        norm_nonneg (u' s), sq_nonneg (‖u' s‖ - ‖vε s - v s‖),
        sq_nonneg (‖vε s‖ - ‖v s‖)]
    have h_mono1 : ∫ s in Set.Icc t₁ t₂, |u'ε s (vε s) - u' s (v s)| ≤
        ∫ s in Set.Icc t₁ t₂, (‖u'ε s - u' s‖ * ‖vε s‖ + ‖u' s‖ * ‖vε s - v s‖) := by
      refine setIntegral_mono_on ?_ ((hA_int.add hB_int).mono_set hsub_icc)
        measurableSet_Icc fun s _ => ?_
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht12).mp hdiff_int.abs)
      · have hsplit : u'ε s (vε s) - u' s (v s) =
            (u'ε s - u' s) (vε s) + u' s (vε s - v s) := by
          simp [map_sub]
        have htri : |u'ε s (vε s) - u' s (v s)| ≤
            |(u'ε s - u' s) (vε s)| + |u' s (vε s - v s)| := by
          rw [hsplit]; exact abs_add_le _ _
        have hle1 : |(u'ε s - u' s) (vε s)| ≤ ‖u'ε s - u' s‖ * ‖vε s‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (u'ε s - u' s) (vε s)
        have hle2 : |u' s (vε s - v s)| ≤ ‖u' s‖ * ‖vε s - v s‖ := by
          simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (u' s) (vε s - v s)
        linarith
    have h_mono2 : ∫ s in Set.Icc t₁ t₂, (‖u'ε s - u' s‖ * ‖vε s‖ + ‖u' s‖ * ‖vε s - v s‖) ≤
        ∫ s in Set.Icc a (b - ε₀), (‖u'ε s - u' s‖ * ‖vε s‖ + ‖u' s‖ * ‖vε s - v s‖) :=
      setIntegral_mono_set (hA_int.add hB_int)
        (ae_of_all _ fun s => add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        (Eventually.of_forall hsub_icc)
    exact h1.trans (h_mono1.trans h_mono2)
  have hsplit_int : ∫ s in Set.Icc a (b - ε₀),
      (‖u'ε s - u' s‖ * ‖vε s‖ + ‖u' s‖ * ‖vε s - v s‖) =
      (∫ s in Set.Icc a (b - ε₀), ‖u'ε s - u' s‖ * ‖vε s‖) +
        (∫ s in Set.Icc a (b - ε₀), ‖u' s‖ * ‖vε s - v s‖) := by
    have hu'_diff_meas : AEStronglyMeasurable (fun s => u'ε s - u' s)
        (volume.restrict (Set.Icc a (b - ε₀))) :=
      (mollify_continuous hε hu'_int).aestronglyMeasurable.sub
        (hu'_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl))
    have hv_diff_meas : AEStronglyMeasurable (fun s => vε s - v s)
        (volume.restrict (Set.Icc a (b - ε₀))) :=
      (mollify_continuous hε hv_int).aestronglyMeasurable.sub
        (hv_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl))
    have hvε_meas : AEStronglyMeasurable vε (volume.restrict (Set.Icc a (b - ε₀))) :=
      (mollify_continuous hε hv_int).aestronglyMeasurable
    have hu'_sub_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a (b - ε₀))) :=
      hu'_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl)
    have hA_int : IntegrableOn (fun s => ‖u'ε s - u' s‖ * ‖vε s‖) (Set.Icc a (b - ε₀)) := by
      have hdom : IntegrableOn (fun s => 2 * (‖u'ε s‖ ^ 2 + ‖u' s‖ ^ 2) + ‖vε s‖ ^ 2)
          (Set.Icc a (b - ε₀)) := by
        have h1' : IntegrableOn (fun s => ‖u'ε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
          (((mollify_continuous hε hu'_int).norm.pow 2).continuousOn).integrableOn_Icc
        have h2' : IntegrableOn (fun s => ‖vε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
          (((mollify_continuous hε hv_int).norm.pow 2).continuousOn).integrableOn_Icc
        exact ((h1'.add (hu'_sq.mono_set hsub_ab)).const_mul 2).add h2'
      refine hdom.mono' (hu'_diff_meas.norm.mul hvε_meas.norm) (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have htr : ‖u'ε s - u' s‖ ≤ ‖u'ε s‖ + ‖u' s‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (u'ε s), norm_nonneg (u' s), norm_nonneg (u'ε s - u' s),
        norm_nonneg (vε s), sq_nonneg (‖u'ε s - u' s‖ - ‖vε s‖),
        sq_nonneg (‖u'ε s‖ - ‖u' s‖)]
    have hB_int : IntegrableOn (fun s => ‖u' s‖ * ‖vε s - v s‖) (Set.Icc a (b - ε₀)) := by
      have hdom : IntegrableOn (fun s => ‖u' s‖ ^ 2 + 2 * (‖vε s‖ ^ 2 + ‖v s‖ ^ 2))
          (Set.Icc a (b - ε₀)) := by
        have h2' : IntegrableOn (fun s => ‖vε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
          (((mollify_continuous hε hv_int).norm.pow 2).continuousOn).integrableOn_Icc
        exact (hu'_sq.mono_set hsub_ab).add ((h2'.add (hv_sq.mono_set hsub_ab)).const_mul 2)
      refine hdom.mono' (hu'_sub_meas.norm.mul hv_diff_meas.norm) (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have htr : ‖vε s - v s‖ ≤ ‖vε s‖ + ‖v s‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (vε s), norm_nonneg (v s), norm_nonneg (vε s - v s),
        norm_nonneg (u' s), sq_nonneg (‖u' s‖ - ‖vε s - v s‖),
        sq_nonneg (‖vε s‖ - ‖v s‖)]
    exact integral_add hA_int hB_int
  have hCS1 : ∫ s in Set.Icc a (b - ε₀), ‖u'ε s - u' s‖ * ‖vε s‖ ≤
      Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖u'ε s - u' s‖ ^ 2) * Bv := by
    have hu'_diff_meas : AEStronglyMeasurable (fun s => ‖u'ε s - u' s‖)
        (volume.restrict (Set.Icc a (b - ε₀))) :=
      ((mollify_continuous hε hu'_int).aestronglyMeasurable.sub
        (hu'_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl))).norm
    have hvε_norm_meas : AEStronglyMeasurable (fun s => ‖vε s‖)
        (volume.restrict (Set.Icc a (b - ε₀))) :=
      (mollify_continuous hε hv_int).norm.aestronglyMeasurable
    have hu'_diff_sq : IntegrableOn (fun s => ‖u'ε s - u' s‖ ^ 2) (Set.Icc a (b - ε₀)) := by
      have h1' : IntegrableOn (fun s => ‖u'ε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
        (((mollify_continuous hε hu'_int).norm.pow 2).continuousOn).integrableOn_Icc
      refine ((h1'.add (hu'_sq.mono_set hsub_ab)).const_mul 2).mono' (hu'_diff_meas.pow 2)
        (ae_of_all _ fun s => ?_)
      have htr : ‖u'ε s - u' s‖ ≤ ‖u'ε s‖ + ‖u' s‖ := norm_sub_le _ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖u'ε s - u' s‖ ^ 2 ≤ 2 * (‖u'ε s‖ ^ 2 + ‖u' s‖ ^ 2)
      nlinarith [norm_nonneg (u'ε s), norm_nonneg (u' s), norm_nonneg (u'ε s - u' s),
        sq_nonneg (‖u'ε s‖ - ‖u' s‖)]
    have hvε_sq : IntegrableOn (fun s => ‖vε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
      (((mollify_continuous hε hv_int).norm.pow 2).continuousOn).integrableOn_Icc
    have hcs := integral_mul_le_sqrt_mul_sqrt measurableSet_Icc hu'_diff_meas hvε_norm_meas
      hu'_diff_sq hvε_sq
    have h_abs_eq : ∫ s in Set.Icc a (b - ε₀), |‖u'ε s - u' s‖| * |‖vε s‖| =
        ∫ s in Set.Icc a (b - ε₀), ‖u'ε s - u' s‖ * ‖vε s‖ := by
      refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    rw [h_abs_eq] at hcs
    have hcontr_v : Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖vε s‖ ^ 2) ≤ Bv :=
      Real.sqrt_le_sqrt (mollify_l2_contraction hε hab' (by linarith) hv_meas hv_sq)
    exact hcs.trans (mul_le_mul_of_nonneg_left hcontr_v (Real.sqrt_nonneg _))
  have hCS2 : ∫ s in Set.Icc a (b - ε₀), ‖u' s‖ * ‖vε s - v s‖ ≤
      Au' * Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖vε s - v s‖ ^ 2) := by
    have hv_diff_meas : AEStronglyMeasurable (fun s => ‖vε s - v s‖)
        (volume.restrict (Set.Icc a (b - ε₀))) :=
      ((mollify_continuous hε hv_int).aestronglyMeasurable.sub
        (hv_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl))).norm
    have hu'_norm_meas : AEStronglyMeasurable (fun s => ‖u' s‖)
        (volume.restrict (Set.Icc a (b - ε₀))) :=
      (hu'_meas.mono_measure (Measure.restrict_mono hsub_ab le_rfl)).norm
    have hv_diff_sq : IntegrableOn (fun s => ‖vε s - v s‖ ^ 2) (Set.Icc a (b - ε₀)) := by
      have h2' : IntegrableOn (fun s => ‖vε s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
        (((mollify_continuous hε hv_int).norm.pow 2).continuousOn).integrableOn_Icc
      refine ((h2'.add (hv_sq.mono_set hsub_ab)).const_mul 2).mono' (hv_diff_meas.pow 2)
        (ae_of_all _ fun s => ?_)
      have htr : ‖vε s - v s‖ ≤ ‖vε s‖ + ‖v s‖ := norm_sub_le _ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖vε s - v s‖ ^ 2 ≤ 2 * (‖vε s‖ ^ 2 + ‖v s‖ ^ 2)
      nlinarith [norm_nonneg (vε s), norm_nonneg (v s), norm_nonneg (vε s - v s),
        sq_nonneg (‖vε s‖ - ‖v s‖)]
    have hcs := integral_mul_le_sqrt_mul_sqrt measurableSet_Icc hu'_norm_meas hv_diff_meas
      (hu'_sq.mono_set hsub_ab) hv_diff_sq
    have h_abs_eq : ∫ s in Set.Icc a (b - ε₀), |‖u' s‖| * |‖vε s - v s‖| =
        ∫ s in Set.Icc a (b - ε₀), ‖u' s‖ * ‖vε s - v s‖ := by
      refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    rw [h_abs_eq] at hcs
    have hu'_le : Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖u' s‖ ^ 2) ≤ Au' :=
      Real.sqrt_le_sqrt (setIntegral_mono_set hu'_sq (ae_of_all _ fun _ => sq_nonneg _)
        (Eventually.of_forall hsub_ab))
    exact hcs.trans (mul_le_mul_of_nonneg_right hu'_le (Real.sqrt_nonneg _))
  exact h_abs_le.trans (hsplit_int.le.trans (add_le_add hCS1 hCS2))

private lemma weak_product_rule_subinterval {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) {a b ε₀ : ℝ} (hε₀ : 0 < ε₀) (hab : a ≤ b - ε₀)
    {uH : ℝ → H} {u : ℝ → V} {u' : ℝ → (V →L[ℝ] ℝ)}
    (huH_cont : ContinuousOn uH (Set.Icc a b))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)))
    (hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b))
    (huH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), uH s = ι (u s))
    (hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)))
    (hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b))
    (hu_weak : ∀ (x : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (uH t₂) (ι x) - inner ℝ (uH t₁) (ι x) = ∫ s in t₁..t₂, u' s x)
    {vH : ℝ → H} {v : ℝ → V} {v' : ℝ → (V →L[ℝ] ℝ)}
    (hvH_cont : ContinuousOn vH (Set.Icc a b))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc a b)))
    (hv_sq : IntegrableOn (fun s => ‖v s‖ ^ 2) (Set.Icc a b))
    (hvH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), vH s = ι (v s))
    (hv'_meas : AEStronglyMeasurable v' (volume.restrict (Set.Icc a b)))
    (hv'_sq : IntegrableOn (fun s => ‖v' s‖ ^ 2) (Set.Icc a b))
    (hv_weak : ∀ (x : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (vH t₂) (ι x) - inner ℝ (vH t₁) (ι x) = ∫ s in t₁..t₂, v' s x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a (b - ε₀)) (ht₂ : t₂ ∈ Set.Icc a (b - ε₀)) :
    inner ℝ (uH t₂) (vH t₂) - inner ℝ (uH t₁) (vH t₁) =
      ∫ s in t₁..t₂, (u' s (v s) + v' s (u s)) := by
  have hab' : a ≤ b := by linarith
  have hu_int : IntegrableOn u (Set.Icc a b) := integrableOn_of_sq_integrable hu_meas hu_sq
  have hv_int : IntegrableOn v (Set.Icc a b) := integrableOn_of_sq_integrable hv_meas hv_sq
  have hu'_int : IntegrableOn u' (Set.Icc a b) := integrableOn_of_sq_integrable hu'_meas hu'_sq
  have hv'_int : IntegrableOn v' (Set.Icc a b) := integrableOn_of_sq_integrable hv'_meas hv'_sq
  have hιu_eq : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
      ι (mollify a b ε u t) = mollify a b ε uH t := by
    intro ε hε t
    rw [mollify_continuousLinearMap_comp ι hε hu_int t]
    unfold mollify
    refine integral_congr_ae ?_
    filter_upwards [huH_ae] with s hs
    simp [Function.comp_apply, hs]
  have hιv_eq : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ,
      ι (mollify a b ε v t) = mollify a b ε vH t := by
    intro ε hε t
    rw [mollify_continuousLinearMap_comp ι hε hv_int t]
    unfold mollify
    refine integral_congr_ae ?_
    filter_upwards [hvH_ae] with s hs
    simp [Function.comp_apply, hs]
  have h_eps_eq : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      inner ℝ (mollify a b ε uH t₂) (mollify a b ε vH t₂) -
        inner ℝ (mollify a b ε uH t₁) (mollify a b ε vH t₁) =
      ∫ s in t₁..t₂,
        (mollify a b ε u' s (mollify a b ε v s) + mollify a b ε v' s (mollify a b ε u s)) := by
    intro ε hε hε_le
    rw [← hιu_eq ε hε t₂, ← hιv_eq ε hε t₂, ← hιu_eq ε hε t₁, ← hιv_eq ε hε t₁]
    let uε := mollify a b ε u
    let vε := mollify a b ε v
    let u'ε := mollify a b ε u'
    let v'ε := mollify a b ε v'
    let uε' : ℝ → V := fun s => ∫ τ in Set.Icc a b, mollKernelEpsDeriv ε (s - τ) • u τ
    let vε' : ℝ → V := fun s => ∫ τ in Set.Icc a b, mollKernelEpsDeriv ε (s - τ) • v τ
    let F : ℝ → ℝ := fun s => inner ℝ (ι (uε s)) (ι (vε s))
    let F' : ℝ → ℝ := fun s => u'ε s (vε s) + v'ε s (uε s)
    have hF_deriv : ∀ s ∈ Set.uIcc t₁ t₂, HasDerivAt F (F' s) s := by
      intro s hs
      have hs_sub : s ∈ Set.Icc a (b - ε₀) := by
        rw [Set.mem_uIcc] at hs
        rcases hs with h | h
        · exact ⟨le_trans ht₁.1 h.1, le_trans h.2 ht₂.2⟩
        · exact ⟨le_trans ht₂.1 h.1, le_trans h.2 ht₁.2⟩
      have hu1 : HasDerivAt (fun r => ι (uε r)) (ι (uε' s)) s :=
        ι.hasFDerivAt.comp_hasDerivAt s (mollify_hasDerivAt hε hu_int s)
      have hv1 : HasDerivAt (fun r => ι (vε r)) (ι (vε' s)) s :=
        ι.hasFDerivAt.comp_hasDerivAt s (mollify_hasDerivAt hε hv_int s)
      have hprod := hu1.inner ℝ hv1
      refine hprod.congr_deriv ?_
      have h1 : inner ℝ (ι (uε' s)) (ι (vε s)) = u'ε s (vε s) := by
        have hd := congrArg (fun φ : V →L[ℝ] ℝ => φ (vε s))
          (mollify_hilbertDual_eq ι hε₀ hε hε_le hu_meas hu_sq huH_ae
            hu'_meas hu'_sq hu_weak hs_sub)
        simpa [hilbertDual] using hd
      have h2 : inner ℝ (ι (uε s)) (ι (vε' s)) = v'ε s (uε s) := by
        rw [real_inner_comm]
        have hd := congrArg (fun φ : V →L[ℝ] ℝ => φ (uε s))
          (mollify_hilbertDual_eq ι hε₀ hε hε_le hv_meas hv_sq hvH_ae
            hv'_meas hv'_sq hv_weak hs_sub)
        simpa [hilbertDual] using hd
      dsimp [F']
      linarith
    have hF'_cont : Continuous F' := by
      have hu'c : Continuous u'ε := mollify_continuous hε hu'_int
      have hv'c : Continuous v'ε := mollify_continuous hε hv'_int
      have huc : Continuous uε := mollify_continuous hε hu_int
      have hvc : Continuous vε := mollify_continuous hε hv_int
      have h1 : Continuous (fun s => u'ε s (vε s)) :=
        isBoundedBilinearMap_apply.continuous.comp (hu'c.prodMk hvc)
      have h2 : Continuous (fun s => v'ε s (uε s)) :=
        isBoundedBilinearMap_apply.continuous.comp (hv'c.prodMk huc)
      exact h1.add h2
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
      (hF'_cont.intervalIntegrable t₁ t₂)).symm
  have hLHS : Tendsto (fun ε => inner ℝ (mollify a b ε uH t₂) (mollify a b ε vH t₂) -
      inner ℝ (mollify a b ε uH t₁) (mollify a b ε vH t₁)) (𝓝[>] 0)
      (𝓝 (inner ℝ (uH t₂) (vH t₂) - inner ℝ (uH t₁) (vH t₁))) := by
    have h1 : Tendsto (fun ε => inner ℝ (mollify a b ε uH t₂) (mollify a b ε vH t₂))
        (𝓝[>] 0) (𝓝 (inner ℝ (uH t₂) (vH t₂))) :=
      (mollify_tendsto_pointwise_of_continuousOn hε₀ huH_cont ht₂).inner
        (mollify_tendsto_pointwise_of_continuousOn hε₀ hvH_cont ht₂)
    have h2 : Tendsto (fun ε => inner ℝ (mollify a b ε uH t₁) (mollify a b ε vH t₁))
        (𝓝[>] 0) (𝓝 (inner ℝ (uH t₁) (vH t₁))) :=
      (mollify_tendsto_pointwise_of_continuousOn hε₀ huH_cont ht₁).inner
        (mollify_tendsto_pointwise_of_continuousOn hε₀ hvH_cont ht₁)
    exact h1.sub h2
  have hRHS : Tendsto (fun ε => ∫ s in t₁..t₂,
      (mollify a b ε u' s (mollify a b ε v s) + mollify a b ε v' s (mollify a b ε u s))) (𝓝[>] 0)
      (𝓝 (∫ s in t₁..t₂, (u' s (v s) + v' s (u s)))) := by
    have hA := weak_dual_pairing_tendsto hε₀ hab hu'_meas hu'_sq hv_meas hv_sq ht₁ ht₂
    have hB := weak_dual_pairing_tendsto hε₀ hab hv'_meas hv'_sq hu_meas hu_sq ht₁ ht₂
    have hsub_ab : Set.uIcc t₁ t₂ ⊆ Set.Icc a b := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with h | h
      · exact ⟨le_trans ht₁.1 h.1, by linarith [h.2, ht₂.2]⟩
      · exact ⟨le_trans ht₂.1 h.1, by linarith [h.2, ht₁.2]⟩
    have huv_int : IntervalIntegrable (fun s => u' s (v s)) volume t₁ t₂ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab').mpr
        (dual_apply_integrableOn hu'_meas hu'_sq hv_meas hv_sq)).mono_set
        (by rwa [Set.uIcc_of_le hab'])
    have hvu_int : IntervalIntegrable (fun s => v' s (u s)) volume t₁ t₂ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab').mpr
        (dual_apply_integrableOn hv'_meas hv'_sq hu_meas hu_sq)).mono_set
        (by rwa [Set.uIcc_of_le hab'])
    have hev_add : (fun ε => ∫ s in t₁..t₂,
        (mollify a b ε u' s (mollify a b ε v s) + mollify a b ε v' s (mollify a b ε u s))) =ᶠ[
        𝓝[>] 0]
        (fun ε => (∫ s in t₁..t₂, mollify a b ε u' s (mollify a b ε v s)) +
          (∫ s in t₁..t₂, mollify a b ε v' s (mollify a b ε u s))) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε_pos
      have h1 : Continuous (fun s => mollify a b ε u' s (mollify a b ε v s)) :=
        isBoundedBilinearMap_apply.continuous.comp
          ((mollify_continuous hε_pos hu'_int).prodMk (mollify_continuous hε_pos hv_int))
      have h2 : Continuous (fun s => mollify a b ε v' s (mollify a b ε u s)) :=
        isBoundedBilinearMap_apply.continuous.comp
          ((mollify_continuous hε_pos hv'_int).prodMk (mollify_continuous hε_pos hu_int))
      exact intervalIntegral.integral_add
        (h1.intervalIntegrable t₁ t₂) (h2.intervalIntegrable t₁ t₂)
    rw [intervalIntegral.integral_add huv_int hvu_int]
    exact (hA.add hB).congr' hev_add.symm
  have hev : (fun ε => inner ℝ (mollify a b ε uH t₂) (mollify a b ε vH t₂) -
      inner ℝ (mollify a b ε uH t₁) (mollify a b ε vH t₁)) =ᶠ[𝓝[>] 0]
      (fun ε => ∫ s in t₁..t₂,
        (mollify a b ε u' s (mollify a b ε v s) + mollify a b ε v' s (mollify a b ε u s))) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact h_eps_eq ε hε.1 hε.2.le
  exact tendsto_nhds_unique (hLHS.congr' hev) hRHS

private lemma weak_product_rule {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) {a b : ℝ} (hab : a ≤ b)
    {uH : ℝ → H} {u : ℝ → V} {u' : ℝ → (V →L[ℝ] ℝ)}
    (huH_cont : ContinuousOn uH (Set.Icc a b))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)))
    (hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b))
    (huH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), uH s = ι (u s))
    (hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)))
    (hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b))
    (hu_weak : ∀ (x : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (uH t₂) (ι x) - inner ℝ (uH t₁) (ι x) = ∫ s in t₁..t₂, u' s x)
    {vH : ℝ → H} {v : ℝ → V} {v' : ℝ → (V →L[ℝ] ℝ)}
    (hvH_cont : ContinuousOn vH (Set.Icc a b))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc a b)))
    (hv_sq : IntegrableOn (fun s => ‖v s‖ ^ 2) (Set.Icc a b))
    (hvH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), vH s = ι (v s))
    (hv'_meas : AEStronglyMeasurable v' (volume.restrict (Set.Icc a b)))
    (hv'_sq : IntegrableOn (fun s => ‖v' s‖ ^ 2) (Set.Icc a b))
    (hv_weak : ∀ (x : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (vH t₂) (ι x) - inner ℝ (vH t₁) (ι x) = ∫ s in t₁..t₂, v' s x)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) :
    inner ℝ (uH t₂) (vH t₂) - inner ℝ (uH t₁) (vH t₁) =
      ∫ s in t₁..t₂, (u' s (v s) + v' s (u s)) := by
  wlog ht12 : t₁ ≤ t₂ generalizing t₁ t₂ with h
  · have h1 := h ht₂ ht₁ (le_of_not_ge ht12)
    rw [intervalIntegral.integral_symm t₁ t₂] at h1
    linarith
  by_cases heq : t₁ = t₂
  · subst heq; simp
  have hlt : t₁ < t₂ := lt_of_le_of_ne ht12 heq
  by_cases ht2b : t₂ < b
  · have hε₀ : 0 < b - t₂ := sub_pos.mpr ht2b
    have hsub : a ≤ b - (b - t₂) := by linarith [ht₁.1]
    exact weak_product_rule_subinterval ι hε₀ hsub huH_cont hu_meas hu_sq huH_ae
      hu'_meas hu'_sq hu_weak hvH_cont hv_meas hv_sq hvH_ae hv'_meas hv'_sq hv_weak
      ⟨ht₁.1, by linarith⟩ ⟨ht₂.1, by linarith⟩
  · have ht2_eq : t₂ = b := le_antisymm ht₂.2 (not_lt.mp ht2b)
    subst t₂
    have hlt_b : a < b := lt_of_le_of_lt ht₁.1 hlt
    have huv_int : IntervalIntegrable (fun s => u' s (v s) + v' s (u s)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((dual_apply_integrableOn hu'_meas hu'_sq hv_meas hv_sq).add
          (dual_apply_integrableOn hv'_meas hv'_sq hu_meas hu_sq))
    have hLHS_tend : Tendsto (fun s => inner ℝ (uH s) (vH s) - inner ℝ (uH t₁) (vH t₁))
        (𝓝[<] b) (𝓝 (inner ℝ (uH b) (vH b) - inner ℝ (uH t₁) (vH t₁))) := by
      have hcont : ContinuousOn (fun s => inner ℝ (uH s) (vH s) - inner ℝ (uH t₁) (vH t₁))
          (Set.Icc a b) := (huH_cont.inner hvH_cont).sub continuousOn_const
      exact ((hcont b (right_mem_Icc.mpr hab)).tendsto).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hlt_b))
    have hRHS_tend : Tendsto (fun s => ∫ τ in t₁..s, (u' τ (v τ) + v' τ (u τ)))
        (𝓝[<] b) (𝓝 (∫ τ in t₁..b, (u' τ (v τ) + v' τ (u τ)))) := by
      have hcont_int : ContinuousOn (fun s => ∫ τ in t₁..s, (u' τ (v τ) + v' τ (u τ)))
          (Set.Icc a b) := by
        have hc := intervalIntegral.continuousOn_primitive_interval' huv_int
          (by rw [Set.uIcc_of_le hab]; exact ht₁)
        rwa [Set.uIcc_of_le hab] at hc
      exact ((hcont_int b (right_mem_Icc.mpr hab)).tendsto).mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hlt_b))
    have hev : (fun s => inner ℝ (uH s) (vH s) - inner ℝ (uH t₁) (vH t₁)) =ᶠ[𝓝[<] b]
        (fun s => ∫ τ in t₁..s, (u' τ (v τ) + v' τ (u τ))) := by
      filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
      have hs_ab : s ∈ Set.Icc a b := ⟨le_trans ht₁.1 hs.1.le, hs.2.le⟩
      have hε₀ : 0 < b - s := sub_pos.mpr hs.2
      have hsub : a ≤ b - (b - s) := by linarith [ht₁.1, hs.1]
      exact weak_product_rule_subinterval ι hε₀ hsub huH_cont hu_meas hu_sq huH_ae
        hu'_meas hu'_sq hu_weak hvH_cont hv_meas hv_sq hvH_ae hv'_meas hv'_sq hv_weak
        ⟨ht₁.1, by linarith [hs.1]⟩ ⟨hs_ab.1, by linarith⟩
    exact tendsto_nhds_unique (hLHS_tend.congr' hev) hRHS_tend

private lemma weak_exp_norm_sq_sub {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) {C0 a b : ℝ} (hab : a ≤ b)
    {uH : ℝ → H} {u : ℝ → V} {u' : ℝ → (V →L[ℝ] ℝ)}
    (huH_cont : ContinuousOn uH (Set.Icc a b))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)))
    (hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b))
    (huH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), uH s = ι (u s))
    (hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)))
    (hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b))
    (hu_weak : ∀ (x : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (uH t₂) (ι x) - inner ℝ (uH t₁) (ι x) = ∫ s in t₁..t₂, u' s x)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    Real.exp (-2 * C0 * (t - a)) * ‖uH t‖ ^ 2 - ‖uH a‖ ^ 2 =
      ∫ s in a..t, Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s) - 2 * C0 * ‖uH s‖ ^ 2) := by
  let ψ : ℝ → ℝ := fun s => 2 * u' s (u s)
  have hψ_icc : IntegrableOn ψ (Set.Icc a b) :=
    (dual_apply_integrableOn hu'_meas hu'_sq hu_meas hu_sq).const_mul 2
  have hnorm_eq : ∀ s ∈ Set.Icc a b, ‖uH s‖ ^ 2 = ‖uH a‖ ^ 2 + ∫ τ in a..s, ψ τ := by
    intro s hs
    have hpr := weak_product_rule ι hab huH_cont hu_meas hu_sq huH_ae hu'_meas hu'_sq hu_weak
      huH_cont hu_meas hu_sq huH_ae hu'_meas hu'_sq hu_weak (left_mem_Icc.mpr hab) hs
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hpr
    have heq : ∫ τ in a..s, (u' τ (u τ) + u' τ (u τ)) = ∫ τ in a..s, ψ τ := by
      refine intervalIntegral.integral_congr fun τ _ => by dsimp [ψ]; ring
    rw [heq] at hpr
    linarith
  let φ : ℝ → ℝ := fun s => Real.exp (-2 * C0 * (s - a))
  let φ' : ℝ → ℝ := fun s => -2 * C0 * Real.exp (-2 * C0 * (s - a))
  have hφ_cont : Continuous φ :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have hlin : HasDerivAt (fun r : ℝ => -2 * C0 * (r - a)) (-2 * C0) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-2 * C0)
    exact (hlin.exp).congr_deriv (by dsimp [φ']; ring)
  have hφ_a : φ a = 1 := by dsimp [φ]; simp
  have hφ'_cont : Continuous φ' := continuous_const.mul hφ_cont
  have hφ'_sub : ∀ c d : ℝ, ∫ s in c..d, φ' s = φ d - φ c :=
    fun c d => intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hφ_deriv s) (hφ'_cont.intervalIntegrable c d)
  have hsub_at : Set.Icc a t ⊆ Set.Icc a b := fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
  have hψ_at : IntegrableOn ψ (Set.Icc a t) := hψ_icc.mono_set hsub_at
  let F : ℝ → ℝ → ℝ := fun s τ => if τ ≤ s then φ' s * ψ τ else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.Icc a t)).prod (volume.restrict (Set.Icc a t))) := by
    have hle : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    exact ((hφ'_cont.aestronglyMeasurable.comp_fst).mul
      (hψ_at.aestronglyMeasurable.comp_snd)).indicator hle |>.congr (ae_of_all _ fun p => by
        by_cases h : p.2 ≤ p.1 <;> simp [Function.uncurry, F, h])
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ Set.Icc a t, |φ' s| ≤ M := by
    obtain ⟨s0, _, hs0⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr ht.1⟩
      (continuous_abs.comp hφ'_cont).continuousOn
    exact ⟨|φ' s0|, fun s hs => hs0 hs⟩
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Icc a t)).prod (volume.restrict (Set.Icc a t))) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc a t)) := ⟨by simp⟩
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Icc a t)) :=
      integrable_const 1
    have h2 : Integrable (fun τ : ℝ => M * ‖ψ τ‖) (volume.restrict (Set.Icc a t)) :=
      hψ_at.norm.const_mul M
    have hdom : Integrable (fun p : ℝ × ℝ => M * ‖ψ p.2‖)
        ((volume.restrict (Set.Icc a t)).prod (volume.restrict (Set.Icc a t))) :=
      (h1.mul_prod h2).congr (ae_of_all _ fun p => by simp)
    refine hdom.mono' hF_meas ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    dsimp [Function.uncurry, F]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM p.1 hp.1) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (le_trans (abs_nonneg _) (hM a (left_mem_Icc.mpr ht.1))) (abs_nonneg _)
  have hF_left : ∫ s in Set.Icc a t, φ' s * ∫ τ in a..s, ψ τ =
      ∫ s in Set.Icc a t, ∫ τ in Set.Icc a t, F s τ := by
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    rw [intervalIntegral.integral_of_le hs.1, ← integral_const_mul]
    have hsub_set : Set.Ioc a s ⊆ Set.Icc a t := fun τ hτ => ⟨hτ.1.le, le_trans hτ.2 hs.2⟩
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ τ ∂volume, τ ≠ a := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with τ hτa
    by_cases hτ : τ ∈ Set.Icc a t
    · by_cases hτs : τ ≤ s
      · have hmem : τ ∈ Set.Ioc a s := ⟨lt_of_le_of_ne hτ.1 hτa.symm, hτs⟩
        simp [F, hτ, hτs, hmem]
      · have hnot : τ ∉ Set.Ioc a s := fun h => hτs h.2
        simp [F, hτ, hτs, hnot]
    · have hnot : τ ∉ Set.Ioc a s := fun h => hτ (hsub_set h)
      simp [F, hτ, hnot]
  have hF_right : ∫ τ in Set.Icc a t, ∫ s in Set.Icc a t, F s τ =
      ∫ τ in Set.Icc a t, (φ t - φ τ) * ψ τ := by
    refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
    have hsub_set : Set.Icc τ t ⊆ Set.Icc a t := fun s hs => ⟨le_trans hτ.1 hs.1, hs.2⟩
    have hzero : ∀ s ∈ Set.Icc a t, s ∉ Set.Icc τ t → F s τ = 0 := by
      intro s hs hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · dsimp [F]
        split_ifs with h
        · linarith
        · rfl
      · exact absurd hs.2 (not_le.mpr hgt)
    rw [← setIntegral_congr_subset_zero hsub_set measurableSet_Icc measurableSet_Icc hzero]
    have heq_in : ∫ s in Set.Icc τ t, F s τ = (∫ s in Set.Icc τ t, φ' s) * ψ τ := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      dsimp [F]
      split_ifs with h
      · rfl
      · exact absurd hs.1 h
    rw [heq_in, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.2, hφ'_sub]
  have hF_ibp : ∫ s in a..t, φ' s * ‖uH s‖ ^ 2 =
      φ t * ‖uH t‖ ^ 2 - ‖uH a‖ ^ 2 - ∫ s in a..t, φ s * ψ s := by
    have h1 : ∫ s in a..t, φ' s * ‖uH s‖ ^ 2 =
        ∫ s in Set.Icc a t, φ' s * (‖uH a‖ ^ 2 + ∫ τ in a..s, ψ τ) := by
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      rw [hnorm_eq s (hsub_at hs)]
    have hI1 : IntegrableOn (fun s => φ' s * ‖uH a‖ ^ 2) (Set.Icc a t) :=
      (hφ'_cont.mul_const _).continuousOn.integrableOn_Icc
    have hI2 : IntegrableOn (fun s => φ' s * ∫ τ in a..s, ψ τ) (Set.Icc a t) volume := by
      have hprod_l : IntegrableOn (fun s => ∫ τ in Set.Icc a t, F s τ) (Set.Icc a t) :=
        hF_int.integral_prod_left
      refine hprod_l.congr_fun (fun s hs => ?_) measurableSet_Icc
      dsimp only
      rw [intervalIntegral.integral_of_le hs.1, ← integral_const_mul]
      have hsub_set : Set.Ioc a s ⊆ Set.Icc a t := fun τ hτ => ⟨hτ.1.le, le_trans hτ.2 hs.2⟩
      rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ τ ∂volume, τ ≠ a := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with τ hτa
      by_cases hτ : τ ∈ Set.Icc a t
      · by_cases hτs : τ ≤ s
        · have hmem : τ ∈ Set.Ioc a s := ⟨lt_of_le_of_ne hτ.1 hτa.symm, hτs⟩
          simp [F, hτ, hτs, hmem]
        · have hnot : τ ∉ Set.Ioc a s := fun h => hτs h.2
          simp [F, hτ, hτs, hnot]
      · have hnot : τ ∉ Set.Ioc a s := fun h => hτ (hsub_set h)
        simp [F, hτ, hnot]
    have hsplit : ∫ s in Set.Icc a t, φ' s * (‖uH a‖ ^ 2 + ∫ τ in a..s, ψ τ) =
        (∫ s in Set.Icc a t, φ' s * ‖uH a‖ ^ 2) +
          ∫ s in Set.Icc a t, φ' s * ∫ τ in a..s, ψ τ := by
      have heq : (fun s => φ' s * (‖uH a‖ ^ 2 + ∫ τ in a..s, ψ τ)) =
          (fun s => φ' s * ‖uH a‖ ^ 2 + φ' s * ∫ τ in a..s, ψ τ) := by ext s; ring
      rw [heq]; exact integral_add hI1 hI2
    have hC1 : ∫ s in Set.Icc a t, φ' s * ‖uH a‖ ^ 2 = (φ t - 1) * ‖uH a‖ ^ 2 := by
      rw [integral_mul_const, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1,
        hφ'_sub, hφ_a]
    have hC2 : ∫ τ in Set.Icc a t, (φ t - φ τ) * ψ τ =
        φ t * (‖uH t‖ ^ 2 - ‖uH a‖ ^ 2) - ∫ s in a..t, φ s * ψ s := by
      have hA : IntegrableOn (fun τ => φ t * ψ τ) (Set.Icc a t) := hψ_at.const_mul (φ t)
      have hB : IntegrableOn (fun τ => φ τ * ψ τ) (Set.Icc a t) := by
        obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, ∀ s ∈ Set.Icc a t, |φ s| ≤ M0 := by
          obtain ⟨s0, _, hs0⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr ht.1⟩
            (continuous_abs.comp hφ_cont).continuousOn
          exact ⟨|φ s0|, fun s hs => hs0 hs⟩
        refine (hψ_at.norm.const_mul M0).mono'
          (hφ_cont.aestronglyMeasurable.mul hψ_at.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM0 s hs) (abs_nonneg _)
      have heq_sub : (fun τ => (φ t - φ τ) * ψ τ) = (fun τ => φ t * ψ τ - φ τ * ψ τ) := by
        ext τ; ring
      rw [heq_sub, integral_sub hA hB, integral_const_mul,
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le ht.1, ← intervalIntegral.integral_of_le ht.1]
      have hnorm_t := hnorm_eq t ht
      have hsub_int : ∫ τ in a..t, ψ τ = ‖uH t‖ ^ 2 - ‖uH a‖ ^ 2 := by linarith
      rw [hsub_int]
    rw [h1, hsplit, hC1, hF_left, integral_integral_swap hF_int, hF_right, hC2]
    ring
  have hB : IntegrableOn (fun τ => φ τ * ψ τ) (Set.Icc a t) := by
    obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, ∀ s ∈ Set.Icc a t, |φ s| ≤ M0 := by
      obtain ⟨s0, _, hs0⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr ht.1⟩
        (continuous_abs.comp hφ_cont).continuousOn
      exact ⟨|φ s0|, fun s hs => hs0 hs⟩
    refine (hψ_at.norm.const_mul M0).mono'
      (hφ_cont.aestronglyMeasurable.mul hψ_at.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM0 s hs) (abs_nonneg _)
  have h_all : ∫ s in a..t, Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s) - 2 * C0 * ‖uH s‖ ^ 2) =
      (∫ s in a..t, φ s * ψ s) + ∫ s in a..t, φ' s * ‖uH s‖ ^ 2 := by
    have hI_ψ : IntervalIntegrable (fun s => φ s * ψ s) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hB
    have hI_φ' : IntervalIntegrable (fun s => φ' s * ‖uH s‖ ^ 2) volume a t :=
      (hφ'_cont.continuousOn.mul
        ((huH_cont.mono hsub_at).norm.pow 2)).intervalIntegrable_of_Icc ht.1
    rw [← intervalIntegral.integral_add hI_ψ hI_φ']
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp [φ, φ', ψ]
    ring
  rw [h_all, hF_ibp]
  dsimp [φ]
  ring

private lemma weak_energy_L2_and_sup_bounds {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)} {f : ℝ → V →L[ℝ] ℝ}
    {uH : ℝ → H} {u : ℝ → V} {u' : ℝ → (V →L[ℝ] ℝ)}
    (hB : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2)
    (hf : IntegrableOn (fun s => ‖f s‖ ^ 2) (Set.Icc a b))
    (hsol : IsWeakParabolicEnergySolution ι L B f a b uH u u') :
    (∀ t ∈ Set.Icc a b,
      ‖uH t‖ ^ 2 ≤
        Real.exp (4 * C0) * (‖uH a‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2)) ∧
    ∫ s in Set.Icc a b, ‖u s‖ ^ 2 ≤
      (2 / c0) * Real.exp (4 * C0) *
        (‖uH a‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) := by
  rcases hsol with ⟨huH_cont, hu_meas, hu_sq, huH_ae, hu'_meas, hu'_sq, hu_weak, hu_eq⟩
  have hcore : ∀ t ∈ Set.Icc a b,
      Real.exp (-2 * C0 * (t - a)) * ‖uH t‖ ^ 2 +
        (c0 / 2) * ∫ s in a..t, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2 ≤
      ‖uH a‖ ^ 2 + (2 / c0) * ∫ s in a..t, ‖f s‖ ^ 2 := by
    intro t ht
    have hid := weak_exp_norm_sq_sub ι (C0 := C0) hab huH_cont hu_meas hu_sq huH_ae
      hu'_meas hu'_sq hu_weak ht
    have hsub_at : Set.Icc a t ⊆ Set.Icc a b := fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩
    have hlhs_int : IntervalIntegrable
        (fun s => Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s) - 2 * C0 * ‖uH s‖ ^ 2))
        volume a t := by
      have hψ_at : IntegrableOn (fun s => 2 * u' s (u s)) (Set.Icc a t) := by
        have hψ_ab : IntegrableOn (fun s => 2 * u' s (u s)) (Set.Icc a b) :=
          (dual_apply_integrableOn hu'_meas hu'_sq hu_meas hu_sq).const_mul 2
        exact hψ_ab.mono_set hsub_at
      have hφ_cont : Continuous (fun s => Real.exp (-2 * C0 * (s - a))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
      have h1 : IntegrableOn (fun s => Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s)))
          (Set.Icc a t) := by
        obtain ⟨M0, hM0⟩ : ∃ M0 : ℝ, ∀ s ∈ Set.Icc a t, |Real.exp (-2 * C0 * (s - a))| ≤ M0 := by
          obtain ⟨s0, _, hs0⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr ht.1⟩
            (continuous_abs.comp hφ_cont).continuousOn
          exact ⟨|Real.exp (-2 * C0 * (s0 - a))|, fun s hs => hs0 hs⟩
        refine (hψ_at.norm.const_mul M0).mono'
          (hφ_cont.aestronglyMeasurable.mul hψ_at.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM0 s hs) (abs_nonneg _)
      have h2 : IntegrableOn (fun s => Real.exp (-2 * C0 * (s - a)) * (2 * C0 * ‖uH s‖ ^ 2))
          (Set.Icc a t) :=
        ((hφ_cont.continuousOn.mul
          (continuousOn_const.mul ((huH_cont.mono hsub_at).norm.pow 2))).integrableOn_Icc)
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have heq : (fun s => Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s) - 2 * C0 * ‖uH s‖ ^ 2)) =
          (fun s => Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s)) -
            Real.exp (-2 * C0 * (s - a)) * (2 * C0 * ‖uH s‖ ^ 2)) := by ext s; ring
      rw [heq]; exact h1.sub h2
    have hrhs_int : IntervalIntegrable
        (fun s => -(c0 / 2) * (Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2) +
          (2 / c0) * ‖f s‖ ^ 2) volume a t := by
      have hu2_at : IntegrableOn (fun s => Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2)
          (Set.Icc a t) := by
        refine (hu_sq.mono_set hsub_at).mono'
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable.mul
            ((hu_meas.mono_measure (Measure.restrict_mono hsub_at le_rfl)).norm.pow 2)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hexp_le : Real.exp (-2 * C0 * (s - a)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
      have hf_at : IntegrableOn (fun s => ‖f s‖ ^ 2) (Set.Icc a t) := hf.mono_set hsub_at
      exact ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hu2_at.const_mul (-(c0 / 2)))).add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hf_at.const_mul (2 / c0)))
    have hae_le : ∀ᵐ s ∂(volume.restrict (Set.Icc a t)),
        Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s) - 2 * C0 * ‖uH s‖ ^ 2) ≤
        -(c0 / 2) * (Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2) + (2 / c0) * ‖f s‖ ^ 2 := by
      have hres : volume.restrict (Set.Icc a t) ≤ volume.restrict (Set.Icc a b) :=
        Measure.restrict_mono hsub_at le_rfl
      filter_upwards [huH_ae.filter_mono (ae_mono hres),
        hu_eq.filter_mono (ae_mono hres),
        ae_restrict_mem measurableSet_Icc] with s hs_uH hs_eq hs_icc
      have hs : s ∈ Set.Icc a b := hsub_at hs_icc
      have hexp_pos : 0 < Real.exp (-2 * C0 * (s - a)) := Real.exp_pos _
      have hexp_le : Real.exp (-2 * C0 * (s - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      have hpair : u' s (u s) = L (u s) (u s) + B s (u s) (u s) + f s (u s) := by
        rw [hs_eq]; rfl
      have hL : L (u s) (u s) ≤ -c0 * ‖u s‖ ^ 2 + C0 * ‖ι (u s)‖ ^ 2 := by
        have := hcoerc (u s); linarith
      have hB_le : B s (u s) (u s) ≤ (c0 / 2) * ‖u s‖ ^ 2 := by
        have h1 : |B s (u s) (u s)| ≤ (c0 / 2) * ‖u s‖ ^ 2 := by
          calc |B s (u s) (u s)| = ‖B s (u s) (u s)‖ := rfl
            _ ≤ ‖B s (u s)‖ * ‖u s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖B s‖ * ‖u s‖) * ‖u s‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ((c0 / 2) * ‖u s‖) * ‖u s‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hB s hs) (norm_nonneg _)) (norm_nonneg _)
            _ = (c0 / 2) * ‖u s‖ ^ 2 := by ring
        exact (le_abs_self _).trans h1
      have hf_le : f s (u s) ≤ (c0 / 4) * ‖u s‖ ^ 2 + (1 / c0) * ‖f s‖ ^ 2 := by
        have h1 : f s (u s) ≤ ‖f s‖ * ‖u s‖ :=
          (le_abs_self _).trans
            (by simpa only [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (f s) (u s))
        have hsq : 0 ≤ (Real.sqrt (c0 / 4) * ‖u s‖ - ‖f s‖ / Real.sqrt c0) ^ 2 := sq_nonneg _
        have hsq_exp :
            (Real.sqrt (c0 / 4) * ‖u s‖ - ‖f s‖ / Real.sqrt c0) ^ 2 =
              (c0 / 4) * ‖u s‖ ^ 2 - ‖f s‖ * ‖u s‖ + (1 / c0) * ‖f s‖ ^ 2 := by
          have hc4 : (Real.sqrt (c0 / 4)) ^ 2 = c0 / 4 := Real.sq_sqrt (by positivity)
          have hc1 : (Real.sqrt c0) ^ 2 = c0 := Real.sq_sqrt hc0.le
          have hrt : Real.sqrt (c0 / 4) = Real.sqrt c0 / 2 := by
            rw [Real.sqrt_div hc0.le]; norm_num
          have hsqrt_ne : Real.sqrt c0 ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
          calc
            (Real.sqrt (c0 / 4) * ‖u s‖ - ‖f s‖ / Real.sqrt c0) ^ 2
              = (Real.sqrt (c0 / 4)) ^ 2 * ‖u s‖ ^ 2 -
                  2 * (Real.sqrt (c0 / 4) / Real.sqrt c0) * (‖f s‖ * ‖u s‖) +
                  ‖f s‖ ^ 2 / (Real.sqrt c0) ^ 2 := by ring
            _ = (c0 / 4) * ‖u s‖ ^ 2 -
                  2 * ((Real.sqrt c0 / 2) / Real.sqrt c0) * (‖f s‖ * ‖u s‖) +
                  ‖f s‖ ^ 2 / c0 := by rw [hc4, hc1, hrt]
            _ = (c0 / 4) * ‖u s‖ ^ 2 - ‖f s‖ * ‖u s‖ + (1 / c0) * ‖f s‖ ^ 2 := by
                field_simp [hsqrt_ne]
        linarith
      have h_inner_eq : ‖uH s‖ ^ 2 = ‖ι (u s)‖ ^ 2 := by rw [hs_uH]
      have h1 : Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s) - 2 * C0 * ‖uH s‖ ^ 2) ≤
          Real.exp (-2 * C0 * (s - a)) * (-(c0 / 2) * ‖u s‖ ^ 2 + (2 / c0) * ‖f s‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hexp_pos.le
        rw [hpair, h_inner_eq]
        have h2f : 2 * ((1 / c0) * ‖f s‖ ^ 2) = (2 / c0) * ‖f s‖ ^ 2 := by ring
        linarith
      have h2 : Real.exp (-2 * C0 * (s - a)) * ((2 / c0) * ‖f s‖ ^ 2) ≤ (2 / c0) * ‖f s‖ ^ 2 := by
        have hnn : 0 ≤ (2 / c0) * ‖f s‖ ^ 2 := by positivity
        nlinarith
      linarith
    have hint_le : ∫ s in a..t,
        Real.exp (-2 * C0 * (s - a)) * (2 * u' s (u s) - 2 * C0 * ‖uH s‖ ^ 2) ≤
        ∫ s in a..t,
          (-(c0 / 2) * (Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2) + (2 / c0) * ‖f s‖ ^ 2) :=
      intervalIntegral.integral_mono_ae_restrict ht.1 hlhs_int hrhs_int hae_le
    have hu2_int : IntervalIntegrable (fun s => Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2)
        volume a t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      refine (hu_sq.mono_set hsub_at).mono'
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable.mul
          ((hu_meas.mono_measure (Measure.restrict_mono hsub_at le_rfl)).norm.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hexp_le : Real.exp (-2 * C0 * (s - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
    have hf_int : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hf.mono_set hsub_at)
    rw [intervalIntegral.integral_add (hu2_int.const_mul _) (hf_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    linarith
  have hf_int_eq : ∀ t ∈ Set.Icc a b,
      ∫ s in a..t, ‖f s‖ ^ 2 ≤ ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun s hs => ⟨hs.1, le_trans hs.2 ht.2⟩)
  constructor
  · intro t ht
    have h1 := hcore t ht
    have hnonneg : 0 ≤ ∫ s in a..t, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => by positivity
    have h2 : Real.exp (-2 * C0 * (t - a)) * ‖uH t‖ ^ 2 ≤
        ‖uH a‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := by
      have h3 := hf_int_eq t ht
      have hc0_nn : 0 ≤ 2 / c0 := by positivity
      nlinarith
    have hexp_ge : Real.exp (-4 * C0) ≤ Real.exp (-2 * C0 * (t - a)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2, hlen])
    have h3 : Real.exp (-4 * C0) * ‖uH t‖ ^ 2 ≤
        ‖uH a‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg _)) h2
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (4 * C0)).le
    have hcancel : Real.exp (4 * C0) * (Real.exp (-4 * C0) * ‖uH t‖ ^ 2) = ‖uH t‖ ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hcancel] at h4
    exact h4
  · have h1 := hcore b (right_mem_Icc.mpr hab)
    have hterm_nn : 0 ≤ Real.exp (-2 * C0 * (b - a)) * ‖uH b‖ ^ 2 := by positivity
    have h2 : (c0 / 2) * ∫ s in a..b, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2 ≤
        ‖uH a‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := by
      have h3 := hf_int_eq b (right_mem_Icc.mpr hab)
      have hc0_nn : 0 ≤ 2 / c0 := by positivity
      nlinarith
    have hu2_int : IntervalIntegrable (fun s => ‖u s‖ ^ 2) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hu_sq
    have hu2_exp_int : IntervalIntegrable (fun s => Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2)
        volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      refine hu_sq.mono'
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable.mul
          (hu_meas.norm.pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hexp_le : Real.exp (-2 * C0 * (s - a)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) hexp_le
    have hlow : Real.exp (-4 * C0) * (∫ s in a..b, ‖u s‖ ^ 2) ≤
        ∫ s in a..b, Real.exp (-2 * C0 * (s - a)) * ‖u s‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab (hu2_int.const_mul _) hu2_exp_int ?_
      intro s hs
      have hexp_ge : Real.exp (-4 * C0) ≤ Real.exp (-2 * C0 * (s - a)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2, hlen])
      exact mul_le_mul_of_nonneg_right hexp_ge (sq_nonneg _)
    have h3 : (c0 / 2) * Real.exp (-4 * C0) * (∫ s in a..b, ‖u s‖ ^ 2) ≤
        ‖uH a‖ ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := by
      have hc2_nn : 0 ≤ c0 / 2 := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h3
      (mul_nonneg (by positivity : 0 ≤ 2 / c0) (Real.exp_pos (4 * C0)).le)
    have hcancel :
        (2 / c0) * Real.exp (4 * C0) * ((c0 / 2) * Real.exp (-4 * C0) * ∫ s in a..b, ‖u s‖ ^ 2) =
          ∫ s in a..b, ‖u s‖ ^ 2 := by
      have hexp1 : Real.exp (4 * C0) * Real.exp (-4 * C0) = 1 := by
        rw [← Real.exp_add]; simp
      have hc1 : (2 / c0) * (c0 / 2) = 1 := by field_simp [hc0.ne']
      calc
        (2 / c0) * Real.exp (4 * C0) * ((c0 / 2) * Real.exp (-4 * C0) * ∫ s in a..b, ‖u s‖ ^ 2)
          = ((2 / c0) * (c0 / 2)) * (Real.exp (4 * C0) * Real.exp (-4 * C0)) *
              ∫ s in a..b, ‖u s‖ ^ 2 := by ring
        _ = ∫ s in a..b, ‖u s‖ ^ 2 := by rw [hc1, hexp1, one_mul, one_mul]
    rw [hcancel, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hmul
    exact hmul

private lemma weak_energy_part1 {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)} {f : ℝ → V →L[ℝ] ℝ}
    {uH : ℝ → H} {u : ℝ → V} {u' : ℝ → (V →L[ℝ] ℝ)}
    (hB : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2)
    (hf : IntegrableOn (fun s => ‖f s‖ ^ 2) (Set.Icc a b))
    (hsol : IsWeakParabolicEnergySolution ι L B f a b uH u u') :
    let K : ℝ := max (Real.exp (4 * C0)) ((2 / c0) * Real.exp (4 * C0))
    let C : ℝ := max (Real.sqrt (K * max 1 (2 / c0))) ((2 / c0) * Real.exp (4 * C0))
    (∀ t ∈ Set.Icc a b, ‖uH t‖ ≤ C * (‖uH a‖ + Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2))) ∧
      Real.sqrt (∫ t in Set.Icc a b, ‖u t‖ ^ 2) ≤
        C * (‖uH a‖ + Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2)) := by
  intro K C
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.exp_pos _)) (le_max_right _ _)
  have ⟨hsup, hl2⟩ := weak_energy_L2_and_sup_bounds ι L hC0 hc0 hcoerc hab hlen hB hf hsol
  set A : ℝ := ‖uH a‖
  set F : ℝ := Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2)
  have hA_nn : 0 ≤ A := norm_nonneg _
  have hF_nn : 0 ≤ F := Real.sqrt_nonneg _
  have hf_nn : 0 ≤ ∫ s in Set.Icc a b, ‖f s‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hF_sq : F ^ 2 = ∫ s in Set.Icc a b, ‖f s‖ ^ 2 := Real.sq_sqrt hf_nn
  have hquad : A ^ 2 + (2 / c0) * (∫ s in Set.Icc a b, ‖f s‖ ^ 2) ≤
      max 1 (2 / c0) * (A + F) ^ 2 := by
    rw [← hF_sq]
    have h1 : 1 ≤ max 1 (2 / c0) := le_max_left _ _
    have h2 : 2 / c0 ≤ max 1 (2 / c0) := le_max_right _ _
    have hAF : 0 ≤ 2 * A * F := by positivity
    nlinarith [sq_nonneg A, sq_nonneg F]
  have hC_ge1 : Real.sqrt (K * max 1 (2 / c0)) ≤ C := le_max_left _ _
  have hC_sq : K * max 1 (2 / c0) ≤ C ^ 2 := by
    have hprod_nn : 0 ≤ K * max 1 (2 / c0) := mul_nonneg hK_pos.le (by positivity)
    rw [← Real.sq_sqrt hprod_nn]
    nlinarith [Real.sqrt_nonneg (K * max 1 (2 / c0))]
  constructor
  · intro t ht
    have h1 : ‖uH t‖ ^ 2 ≤ C ^ 2 * (A + F) ^ 2 := by
      calc ‖uH t‖ ^ 2
          ≤ Real.exp (4 * C0) * (A ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) :=
            hsup t ht
        _ ≤ K * (A ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ K * (max 1 (2 / c0) * (A + F) ^ 2) :=
            mul_le_mul_of_nonneg_left hquad hK_pos.le
        _ = (K * max 1 (2 / c0)) * (A + F) ^ 2 := by ring
        _ ≤ C ^ 2 * (A + F) ^ 2 := mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
    have hrew : C ^ 2 * (A + F) ^ 2 = (C * (A + F)) ^ 2 := by ring
    rw [hrew] at h1
    nlinarith [norm_nonneg (uH t), mul_nonneg hC_pos.le (add_nonneg hA_nn hF_nn)]
  · have h1 : ∫ s in Set.Icc a b, ‖u s‖ ^ 2 ≤ (C * (A + F)) ^ 2 := by
      calc ∫ s in Set.Icc a b, ‖u s‖ ^ 2
          ≤ (2 / c0) * Real.exp (4 * C0) *
              (A ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) := hl2
        _ ≤ K * (A ^ 2 + (2 / c0) * ∫ s in Set.Icc a b, ‖f s‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ K * (max 1 (2 / c0) * (A + F) ^ 2) :=
            mul_le_mul_of_nonneg_left hquad hK_pos.le
        _ = (K * max 1 (2 / c0)) * (A + F) ^ 2 := by ring
        _ ≤ C ^ 2 * (A + F) ^ 2 := mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
        _ = (C * (A + F)) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hC_pos.le (add_nonneg hA_nn hF_nn), h1⟩

/-! ### Section 3: Lions' projection theorem on arbitrary real Hilbert spaces -/

private lemma lions_projection {F Φ : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Φ] [InnerProductSpace ℝ Φ]
    (i : Φ →L[ℝ] F) (E : Φ →ₗ[ℝ] (F →L[ℝ] ℝ))
    {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hi : ∀ φ : Φ, ‖i φ‖ ≤ M * ‖φ‖)
    (hcoerc : ∀ φ : Φ, α * ‖φ‖ ^ 2 ≤ E φ (i φ))
    (ℓ : Φ →L[ℝ] ℝ) :
    ∃ u : F, (∀ φ : Φ, E φ u = ℓ φ) ∧ ‖u‖ ≤ (M / α) * ‖ℓ‖ := by
  let T : Φ →ₗ[ℝ] F :=
    { toFun := fun φ => (InnerProductSpace.toDual ℝ F).symm (E φ)
      map_add' := fun φ₁ φ₂ => by simp
      map_smul' := fun c φ => by simp }
  have hT_inner : ∀ (φ : Φ) (u : F), inner ℝ (T φ) u = E φ u := by
    intro φ u
    exact InnerProductSpace.toDual_symm_apply
  have hT_bound : ∀ φ : Φ, ‖φ‖ ≤ (M / α) * ‖T φ‖ := by
    intro φ
    by_cases hφ : φ = 0
    · subst hφ
      simp only [norm_zero, map_zero]
      positivity
    · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
      have h1 : α * ‖φ‖ ^ 2 ≤ inner ℝ (T φ) (i φ) := by
        rw [hT_inner]
        exact hcoerc φ
      have h2 : inner ℝ (T φ) (i φ) ≤ ‖T φ‖ * ‖i φ‖ := real_inner_le_norm _ _
      have h3 : ‖T φ‖ * ‖i φ‖ ≤ ‖T φ‖ * (M * ‖φ‖) :=
        mul_le_mul_of_nonneg_left (hi φ) (norm_nonneg _)
      have h4 : α * ‖φ‖ ^ 2 ≤ (M * ‖T φ‖) * ‖φ‖ := by linarith
      have h5 : α * ‖φ‖ ≤ M * ‖T φ‖ := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hα]
      linarith
  have hT_inj : Function.Injective T := by
    intro φ₁ φ₂ heq
    have hzero : T (φ₁ - φ₂) = 0 := by rw [map_sub, heq, sub_self]
    have hle := hT_bound (φ₁ - φ₂)
    rw [hzero, norm_zero, mul_zero] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  let R := LinearMap.range T
  let invT : R → Φ := fun y => Classical.choose y.2
  have hinvT_spec : ∀ y : R, T (invT y) = y.1 := fun y => Classical.choose_spec y.2
  have hinvT_add : ∀ y₁ y₂ : R, invT (y₁ + y₂) = invT y₁ + invT y₂ := by
    intro y₁ y₂
    apply hT_inj
    rw [map_add, hinvT_spec, hinvT_spec, hinvT_spec]
    rfl
  have hinvT_smul : ∀ (c : ℝ) (y : R), invT (c • y) = c • invT y := by
    intro c y
    apply hT_inj
    rw [map_smul, hinvT_spec, hinvT_spec]
    rfl
  have hinvT_apply : ∀ φ : Φ, invT ⟨T φ, φ, rfl⟩ = φ := by
    intro φ
    apply hT_inj
    rw [hinvT_spec]
  let ψ : StrongDual ℝ R :=
    { toFun := fun y => ℓ (invT y)
      map_add' := fun y₁ y₂ => by rw [hinvT_add, map_add]
      map_smul' := fun c y => by rw [hinvT_smul, map_smul, smul_eq_mul]; rfl
      cont := by
        refine AddMonoidHomClass.continuous_of_bound
          ({ toFun := fun y => ℓ (invT y)
             map_add' := fun y₁ y₂ => by rw [hinvT_add, map_add]
             map_smul' := fun c y => by rw [hinvT_smul, map_smul, smul_eq_mul]; rfl } : R →ₗ[ℝ] ℝ)
          ((M / α) * ‖ℓ‖) fun y => ?_
        calc ‖ℓ (invT y)‖ ≤ ‖ℓ‖ * ‖invT y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖ℓ‖ * ((M / α) * ‖T (invT y)‖) :=
              mul_le_mul_of_nonneg_left (hT_bound (invT y)) (norm_nonneg _)
          _ = ((M / α) * ‖ℓ‖) * ‖y‖ := by
              rw [hinvT_spec]
              change ‖ℓ‖ * ((M / α) * ‖y.1‖) = ((M / α) * ‖ℓ‖) * ‖y.1‖
              ring }
  have hψ_norm : ‖ψ‖ ≤ (M / α) * ‖ℓ‖ := by
    refine ψ.opNorm_le_bound (by positivity) fun y => ?_
    change ‖ℓ (invT y)‖ ≤ ((M / α) * ‖ℓ‖) * ‖y‖
    calc ‖ℓ (invT y)‖ ≤ ‖ℓ‖ * ‖invT y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ℓ‖ * ((M / α) * ‖T (invT y)‖) :=
          mul_le_mul_of_nonneg_left (hT_bound (invT y)) (norm_nonneg _)
      _ = ((M / α) * ‖ℓ‖) * ‖y‖ := by
          rw [hinvT_spec]
          change ‖ℓ‖ * ((M / α) * ‖y.1‖) = ((M / α) * ‖ℓ‖) * ‖y.1‖
          ring
  obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := exists_extension_norm_eq R ψ
  let u : F := (InnerProductSpace.toDual ℝ F).symm Ψ
  refine ⟨u, ?_, ?_⟩
  · intro φ
    rw [← hT_inner φ u, real_inner_comm]
    change inner ℝ ((InnerProductSpace.toDual ℝ F).symm Ψ) (T φ) = ℓ φ
    rw [InnerProductSpace.toDual_symm_apply]
    have hy := hΨ_ext ⟨T φ, φ, rfl⟩
    change Ψ (T φ) = ℓ (invT ⟨T φ, φ, rfl⟩) at hy
    rw [hy, hinvT_apply]
  · have hu_norm : ‖u‖ = ‖Ψ‖ := (InnerProductSpace.toDual ℝ F).symm.norm_map Ψ
    rw [hu_norm, hΨ_norm]
    exact hψ_norm

/-! ### Section 4: Non-separable existence of weak parabolic solutions -/

private noncomputable def hilbertDualCLM {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] H) : V →L[ℝ] (V →L[ℝ] ℝ) :=
  let lm : V →ₗ[ℝ] (V →L[ℝ] ℝ) :=
    { toFun := hilbertDual ι
      map_add' := fun v₁ v₂ => by
        ext w
        simp [hilbertDual]
      map_smul' := fun c v => by
        ext w
        simp [hilbertDual] }
  AddMonoidHomClass.continuous_of_bound lm (‖ι‖ ^ 2)
    (fun v => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      change |inner ℝ (ι v) (ι w)| ≤ ‖ι‖ ^ 2 * ‖v‖ * ‖w‖
      calc |inner ℝ (ι v) (ι w)| ≤ ‖ι v‖ * ‖ι w‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖ι‖ * ‖v‖) * (‖ι‖ * ‖w‖) :=
            mul_le_mul (ι.le_opNorm v) (ι.le_opNorm w) (norm_nonneg _) (by positivity)
        _ = ‖ι‖ ^ 2 * ‖v‖ * ‖w‖ := by ring)
    |> fun hc => ⟨lm, hc⟩

@[simp]
private lemma hilbertDualCLM_apply {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V →L[ℝ] H) (v w : V) :
    hilbertDualCLM ι v w = inner ℝ (ι v) (ι w) := rfl

private def IsWeakTest {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : ℝ) (hab : a < b) (f : C(Set.Icc a b, V)) : Prop :=
  f ⟨b, right_mem_Icc.mpr hab.le⟩ = 0 ∧
    ∃ (g g' : ℝ → V), Continuous g' ∧ (∀ t : ℝ, HasDerivAt g (g' t) t) ∧
      (∀ t : Set.Icc a b, g t.1 = f t)

private lemma isWeakTest_zero {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (hab : a < b) : IsWeakTest a b hab (0 : C(Set.Icc a b, V)) :=
  ⟨rfl, fun _ => 0, fun _ => 0, continuous_const, fun t => hasDerivAt_const t 0, fun _ => rfl⟩

private lemma isWeakTest_add {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (hab : a < b) {f₁ f₂ : C(Set.Icc a b, V)}
    (h₁ : IsWeakTest a b hab f₁) (h₂ : IsWeakTest a b hab f₂) :
    IsWeakTest a b hab (f₁ + f₂) := by
  rcases h₁ with ⟨hb₁, g₁, g₁', hg₁'_cont, hg₁_deriv, hg₁_eq⟩
  rcases h₂ with ⟨hb₂, g₂, g₂', hg₂'_cont, hg₂_deriv, hg₂_eq⟩
  refine ⟨by simp [hb₁, hb₂], g₁ + g₂, g₁' + g₂', hg₁'_cont.add hg₂'_cont,
    fun t => (hg₁_deriv t).add (hg₂_deriv t), fun t => by simp [hg₁_eq t, hg₂_eq t]⟩

private lemma isWeakTest_smul {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (hab : a < b) (c : ℝ) {f : C(Set.Icc a b, V)}
    (hf : IsWeakTest a b hab f) :
    IsWeakTest a b hab (c • f) := by
  rcases hf with ⟨hb, g, g', hg'_cont, hg_deriv, hg_eq⟩
  refine ⟨by simp [hb], c • g, c • g', hg'_cont.const_smul c,
    fun t => (hg_deriv t).const_smul c, fun t => by simp [hg_eq t]⟩

private def weakTestEvalExt {V : Type} [NormedAddCommGroup V]
    {a b : ℝ} (f : C(Set.Icc a b, V)) (s : ℝ) : V :=
  if h : s ∈ Set.Icc a b then f ⟨s, h⟩ else 0

private lemma weakTestEvalExt_continuousOn {V : Type} [NormedAddCommGroup V]
    {a b : ℝ} (f : C(Set.Icc a b, V)) : ContinuousOn (weakTestEvalExt f) (Set.Icc a b) := by
  have hcomp : Continuous (fun t : Set.Icc a b => f t) := f.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  convert hcomp using 1
  ext ⟨s, hs⟩
  simp [weakTestEvalExt, hs]

private lemma weakTestEvalExt_memLp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (f : C(Set.Icc a b, V)) :
    MemLp (weakTestEvalExt f) 2 (volume.restrict (Set.Icc a b)) := by
  have hcont : ContinuousOn (weakTestEvalExt f) (Set.Icc a b) := weakTestEvalExt_continuousOn f
  have hmeas : AEStronglyMeasurable (weakTestEvalExt f) (volume.restrict (Set.Icc a b)) :=
    hcont.aestronglyMeasurable measurableSet_Icc
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  exact (hcont.norm.pow 2).integrableOn_Icc

private lemma continuousOn_Icc_eq_zero_of_ae {V : Type} [NormedAddCommGroup V]
    {a b : ℝ} (hab : a < b) {f : C(Set.Icc a b, V)}
    (hae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), weakTestEvalExt f s = 0) :
    f = 0 := by
  ext ⟨t, ht⟩
  by_contra hne
  have hpos_norm : 0 < ‖f ⟨t, ht⟩‖ := norm_pos_iff.mpr hne
  have hcont : ContinuousAt (fun x : Set.Icc a b => ‖f x‖) ⟨t, ht⟩ :=
    f.continuous.norm.continuousAt
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont (‖f ⟨t, ht⟩‖ / 2) (half_pos hpos_norm)
  let c := max a (t - r / 2)
  let d := min b (t + r / 2)
  have hcd : c < d := by
    dsimp [c, d]
    exact lt_min (max_lt hab (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith))
  have hsub : Set.Icc c d ⊆ Set.Icc a b := fun s hs =>
    ⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩
  have hvol_pos : 0 < volume (Set.Icc c d) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)
  have hnonempty : (Set.Icc c d ∩ {s : ℝ | weakTestEvalExt f s = 0}).Nonempty := by
    have hzero : volume.restrict (Set.Icc a b) {s : ℝ | weakTestEvalExt f s ≠ 0} = 0 :=
      ae_iff.mp hae
    have hzero_cd : volume.restrict (Set.Icc c d) {s : ℝ | weakTestEvalExt f s ≠ 0} = 0 :=
      nonpos_iff_eq_zero.mp
        ((Measure.restrict_mono hsub le_rfl {s : ℝ | weakTestEvalExt f s ≠ 0}).trans hzero.le)
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub_ne : Set.Icc c d ⊆ {s : ℝ | weakTestEvalExt f s ≠ 0} := by
      intro s hs h0
      exact Set.eq_empty_iff_forall_notMem.mp hempty s ⟨hs, h0⟩
    have hle : volume (Set.Icc c d) ≤
        volume.restrict (Set.Icc c d) {s : ℝ | weakTestEvalExt f s ≠ 0} := by
      rw [← Measure.restrict_apply_self volume (Set.Icc c d)]
      exact measure_mono hsub_ne
    rw [hzero_cd] at hle
    exact (hvol_pos.trans_le hle).false
  obtain ⟨s, hs_cd, hs_eq0⟩ := hnonempty
  have hs_ab : s ∈ Set.Icc a b := hsub hs_cd
  have hdist : dist (⟨s, hs_ab⟩ : Set.Icc a b) ⟨t, ht⟩ < r := by
    change |s - t| < r
    rw [abs_lt]
    have h1 : t - r / 2 ≤ c := le_max_right _ _
    have h2 : d ≤ t + r / 2 := min_le_right _ _
    constructor <;> linarith [hs_cd.1, hs_cd.2]
  have hlt := hr hdist
  have hfs : f ⟨s, hs_ab⟩ = 0 := by
    dsimp [weakTestEvalExt] at hs_eq0
    split_ifs at hs_eq0
    exact hs_eq0
  rw [hfs, norm_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith

private lemma continuous_mul_integral_eq_zero_ae {a b : ℝ} (_hab : a < b) {F : ℝ → ℝ}
    (hF_int : IntegrableOn F (Set.Icc a b))
    (h_orth : ∀ f : ℝ → ℝ, Continuous f → ∫ s in Set.Icc a b, F s * f s = 0) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), F s = 0 := by
  have h_sub_zero : ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ∫ s in Set.Icc c d, F s = 0 := by
    intro c d hac hcd hdb
    let f : ℕ → ℝ → ℝ := fun n x =>
      max 0 (min 1 (min ((n + 1 : ℝ) * (x - c + 1 / (n + 1 : ℝ)))
        ((n + 1 : ℝ) * (d + 1 / (n + 1 : ℝ) - x))))
    have hf_cont : ∀ n : ℕ, Continuous (f n) := by
      intro n
      dsimp [f]
      fun_prop
    have hf_nonneg : ∀ n x, 0 ≤ f n x := fun n x => le_max_left _ _
    have hf_le_one : ∀ n x, f n x ≤ 1 := fun n x =>
      max_le zero_le_one (min_le_left _ _)
    have hf_tend : ∀ x : ℝ,
        Tendsto (fun n : ℕ => F x * f n x) atTop (𝓝 ((Set.Icc c d).indicator F x)) := by
      intro x
      by_cases hx : x ∈ Set.Icc c d
      · have hconst : ∀ n : ℕ, F x * f n x = F x := by
          intro n
          have hn_pos : (0 : ℝ) < n + 1 := by positivity
          have h1 : 1 ≤ (n + 1 : ℝ) * (x - c + 1 / (n + 1 : ℝ)) := by
            have hge : 1 / (n + 1 : ℝ) ≤ x - c + 1 / (n + 1 : ℝ) := by linarith [hx.1]
            calc (1 : ℝ) = (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) := by field_simp [hn_pos.ne']
              _ ≤ (n + 1 : ℝ) * (x - c + 1 / (n + 1 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hge hn_pos.le
          have h2 : 1 ≤ (n + 1 : ℝ) * (d + 1 / (n + 1 : ℝ) - x) := by
            have hge : 1 / (n + 1 : ℝ) ≤ d + 1 / (n + 1 : ℝ) - x := by linarith [hx.2]
            calc (1 : ℝ) = (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) := by field_simp [hn_pos.ne']
              _ ≤ (n + 1 : ℝ) * (d + 1 / (n + 1 : ℝ) - x) :=
                  mul_le_mul_of_nonneg_left hge hn_pos.le
          have hfn1 : f n x = 1 := by
            dsimp [f]
            rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
          rw [hfn1, mul_one]
        simp only [Set.indicator_of_mem hx, hconst]
        exact tendsto_const_nhds
      · rw [Set.indicator_of_notMem hx]
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        have hev0 : ∀ᶠ n : ℕ in atTop, F x * f n x = 0 := by
          rcases hx with hxc | hxd
          · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c - x))
            filter_upwards [Filter.eventually_ge_atTop N] with n hn
            have hN_lt : 1 / (c - x) < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              linarith
            have hcx_pos : 0 < c - x := sub_pos.mpr hxc
            have hn_pos : (0 : ℝ) < n + 1 := by positivity
            have hle0 : (n + 1 : ℝ) * (x - c + 1 / (n + 1 : ℝ)) ≤ 0 := by
              have hinv : 1 / ((n : ℝ) + 1) < c - x := by
                rw [div_lt_iff₀ hn_pos]
                have h1 := (div_lt_iff₀ hcx_pos).mp hN_lt
                linarith
              exact mul_nonpos_of_nonneg_of_nonpos hn_pos.le (by linarith)
            have hf0 : f n x = 0 := by
              dsimp [f]
              have hm1 : min ((n + 1 : ℝ) * (x - c + 1 / (n + 1 : ℝ)))
                  ((n + 1 : ℝ) * (d + 1 / (n + 1 : ℝ) - x)) ≤ 0 :=
                (min_le_left _ _).trans hle0
              have hm2 : min 1 (min ((n + 1 : ℝ) * (x - c + 1 / (n + 1 : ℝ)))
                  ((n + 1 : ℝ) * (d + 1 / (n + 1 : ℝ) - x))) ≤ 0 :=
                (min_le_right _ _).trans hm1
              exact max_eq_left hm2
            rw [hf0, mul_zero]
          · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - d))
            filter_upwards [Filter.eventually_ge_atTop N] with n hn
            have hN_lt : 1 / (x - d) < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              linarith
            have hxd_pos : 0 < x - d := sub_pos.mpr hxd
            have hn_pos : (0 : ℝ) < n + 1 := by positivity
            have hle0 : (n + 1 : ℝ) * (d + 1 / (n + 1 : ℝ) - x) ≤ 0 := by
              have hinv : 1 / ((n : ℝ) + 1) < x - d := by
                rw [div_lt_iff₀ hn_pos]
                have h1 := (div_lt_iff₀ hxd_pos).mp hN_lt
                linarith
              exact mul_nonpos_of_nonneg_of_nonpos hn_pos.le (by linarith)
            have hf0 : f n x = 0 := by
              dsimp [f]
              have hm1 : min ((n + 1 : ℝ) * (x - c + 1 / (n + 1 : ℝ)))
                  ((n + 1 : ℝ) * (d + 1 / (n + 1 : ℝ) - x)) ≤ 0 :=
                (min_le_right _ _).trans hle0
              have hm2 : min 1 (min ((n + 1 : ℝ) * (x - c + 1 / (n + 1 : ℝ)))
                  ((n + 1 : ℝ) * (d + 1 / (n + 1 : ℝ) - x))) ≤ 0 :=
                (min_le_right _ _).trans hm1
              exact max_eq_left hm2
            rw [hf0, mul_zero]
        exact tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm)
    have h_meas : ∀ n : ℕ, AEStronglyMeasurable (fun x => F x * f n x)
        (volume.restrict (Set.Icc a b)) := fun n =>
      hF_int.aestronglyMeasurable.mul (hf_cont n).aestronglyMeasurable
    have h_bound : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (Set.Icc a b)),
        ‖F x * f n x‖ ≤ ‖F x‖ := by
      intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg n x)]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf_le_one n x)
    have hlim := tendsto_integral_of_dominated_convergence (fun x => ‖F x‖) h_meas
      hF_int.norm h_bound (ae_of_all _ hf_tend)
    have hzero_seq : (fun n : ℕ => ∫ x in Set.Icc a b, F x * f n x) = fun _ => 0 := by
      ext n; exact h_orth (f n) (hf_cont n)
    rw [hzero_seq] at hlim
    have heq_0 : ∫ x in Set.Icc a b, (Set.Icc c d).indicator F x = 0 :=
      tendsto_nhds_unique hlim tendsto_const_nhds
    have hsub_cd : Set.Icc c d ⊆ Set.Icc a b := fun s hs => ⟨le_trans hac hs.1, le_trans hs.2 hdb⟩
    rw [setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_self_of_subset_right hsub_cd] at heq_0
    exact heq_0
  -- Apply Lebesgue differentiation on `Ioo a b`
  let Fext : ℝ → ℝ := (Set.Icc a b).indicator F
  have hFext_int : Integrable Fext volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hF_int
  have hleb := (VitaliFamily.ae_tendsto_average
    (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1)
    hFext_int.locallyIntegrable)
  have hleb_ioo : ∀ᵐ x ∂(volume.restrict (Set.Ioo a b)), F x = 0 := by
    have hres_le : volume.restrict (Set.Ioo a b) ≤ volume := Measure.restrict_le_self
    filter_upwards [hleb.filter_mono (ae_mono hres_le),
      ae_restrict_mem measurableSet_Ioo] with x hx_tend hx_ioo
    have hright : Tendsto (fun y => ⨍ τ in Set.Icc x y, Fext τ) (𝓝[>] x) (𝓝 (Fext x)) :=
      hx_tend.comp (Real.tendsto_Icc_vitaliFamily_right x)
    have hev0 : (fun y => ⨍ τ in Set.Icc x y, Fext τ) =ᶠ[𝓝[>] x] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT hx_ioo.2] with y hy
      have hsub_xy : Set.Icc x y ⊆ Set.Icc a b :=
        fun s hs => ⟨le_trans hx_ioo.1.le hs.1, le_trans hs.2 hy.2.le⟩
      have hint0 : ∫ τ in Set.Icc x y, Fext τ = 0 := by
        have h1 : ∫ τ in Set.Icc x y, Fext τ = ∫ τ in Set.Icc x y, F τ :=
          setIntegral_congr_fun measurableSet_Icc fun τ hτ =>
            Set.indicator_of_mem (hsub_xy hτ) F
        rw [h1]
        exact h_sub_zero x y hx_ioo.1.le hy.1 hy.2.le
      simp [setAverage_eq, hint0]
    have hFx : Fext x = 0 := tendsto_nhds_unique hright (tendsto_const_nhds.congr' hev0.symm)
    have hx_icc : x ∈ Set.Icc a b := ⟨hx_ioo.1.le, hx_ioo.2.le⟩
    simpa [Fext, hx_icc] using hFx
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact hleb_ioo

private lemma weakTestEvalExt_zero {V : Type} [NormedAddCommGroup V]
    {a b : ℝ} (s : ℝ) :
    weakTestEvalExt (0 : C(Set.Icc a b, V)) s = 0 := by
  by_cases hs : s ∈ Set.Icc a b <;> simp [weakTestEvalExt, hs]

private lemma weakTestEvalExt_add {V : Type} [NormedAddCommGroup V]
    {a b : ℝ} (f₁ f₂ : C(Set.Icc a b, V)) (s : ℝ) :
    weakTestEvalExt (f₁ + f₂) s = weakTestEvalExt f₁ s + weakTestEvalExt f₂ s := by
  by_cases hs : s ∈ Set.Icc a b <;> simp [weakTestEvalExt, hs]

private lemma weakTestEvalExt_sub {V : Type} [NormedAddCommGroup V]
    {a b : ℝ} (f₁ f₂ : C(Set.Icc a b, V)) (s : ℝ) :
    weakTestEvalExt (f₁ - f₂) s = weakTestEvalExt f₁ s - weakTestEvalExt f₂ s := by
  by_cases hs : s ∈ Set.Icc a b <;> simp [weakTestEvalExt, hs]

private lemma weakTestEvalExt_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (c : ℝ) (f : C(Set.Icc a b, V)) (s : ℝ) :
    weakTestEvalExt (c • f) s = c • weakTestEvalExt f s := by
  by_cases hs : s ∈ Set.Icc a b <;> simp [weakTestEvalExt, hs]

private lemma lions_weak_L2_solution {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (Ltilde : V →L[ℝ] (V →L[ℝ] ℝ)) {c0 : ℝ} (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(Ltilde v v) ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a < b)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)}
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Set.Icc a b)))
    (hB_norm : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2)
    (h : H) :
    ∃ u₀ : ℝ → V,
      AEStronglyMeasurable u₀ (volume.restrict (Set.Icc a b)) ∧
      IntegrableOn (fun s => ‖u₀ s‖ ^ 2) (Set.Icc a b) ∧
      ∀ v : V, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
        inner ℝ (ι (u₀ s)) (ι v) =
          inner ℝ h (ι v) + ∫ τ in a..s, (Ltilde (u₀ τ) + B τ (u₀ τ)) v := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let F := Lp V 2 μ
  let FH := WithLp 2 (F × H)
  let embed : C(Set.Icc a b, V) → FH := fun f =>
    WithLp.toLp 2 ((weakTestEvalExt_memLp f).toLp (weakTestEvalExt f),
      ι (f ⟨a, left_mem_Icc.mpr hab.le⟩))
  have embed_zero : embed 0 = 0 := by
    have h1 : (weakTestEvalExt_memLp (0 : C(Set.Icc a b, V))).toLp
        (weakTestEvalExt (0 : C(Set.Icc a b, V))) = 0 := by
      apply Lp.ext
      filter_upwards [(weakTestEvalExt_memLp (0 : C(Set.Icc a b, V))).coeFn_toLp,
        Lp.coeFn_zero V 2 μ] with s hs1 hs2
      rw [hs1, hs2, Pi.zero_apply, weakTestEvalExt_zero]
    have h2 : ι ((0 : C(Set.Icc a b, V)) ⟨a, left_mem_Icc.mpr hab.le⟩) = 0 := by simp
    change WithLp.toLp 2 (_, _) = WithLp.toLp 2 ((0 : F), (0 : H))
    rw [h1, h2]
  have embed_add : ∀ f₁ f₂ : C(Set.Icc a b, V),
      embed (f₁ + f₂) = embed f₁ + embed f₂ := by
    intro f₁ f₂
    have h1 : (weakTestEvalExt_memLp (f₁ + f₂)).toLp (weakTestEvalExt (f₁ + f₂)) =
        (weakTestEvalExt_memLp f₁).toLp (weakTestEvalExt f₁) +
          (weakTestEvalExt_memLp f₂).toLp (weakTestEvalExt f₂) := by
      apply Lp.ext
      filter_upwards [(weakTestEvalExt_memLp (f₁ + f₂)).coeFn_toLp,
        (weakTestEvalExt_memLp f₁).coeFn_toLp,
        (weakTestEvalExt_memLp f₂).coeFn_toLp,
        Lp.coeFn_add ((weakTestEvalExt_memLp f₁).toLp (weakTestEvalExt f₁))
          ((weakTestEvalExt_memLp f₂).toLp (weakTestEvalExt f₂))] with s h12 h1 h2 hadd
      rw [h12, hadd, Pi.add_apply, h1, h2, weakTestEvalExt_add]
    have h2 : ι ((f₁ + f₂) ⟨a, left_mem_Icc.mpr hab.le⟩) =
        ι (f₁ ⟨a, left_mem_Icc.mpr hab.le⟩) + ι (f₂ ⟨a, left_mem_Icc.mpr hab.le⟩) := by
      simp
    change WithLp.toLp 2 (_, _) = WithLp.toLp 2 (_, _) + WithLp.toLp 2 (_, _)
    rw [h1, h2]
    rfl
  have embed_smul : ∀ (c : ℝ) (f : C(Set.Icc a b, V)),
      embed (c • f) = c • embed f := by
    intro c f
    have h1 : (weakTestEvalExt_memLp (c • f)).toLp (weakTestEvalExt (c • f)) =
        c • (weakTestEvalExt_memLp f).toLp (weakTestEvalExt f) := by
      apply Lp.ext
      filter_upwards [(weakTestEvalExt_memLp (c • f)).coeFn_toLp,
        (weakTestEvalExt_memLp f).coeFn_toLp,
        Lp.coeFn_smul c ((weakTestEvalExt_memLp f).toLp (weakTestEvalExt f))] with s hcf hf hsmul
      rw [hcf, hsmul, Pi.smul_apply, hf, weakTestEvalExt_smul]
    have h2 : ι ((c • f) ⟨a, left_mem_Icc.mpr hab.le⟩) =
        c • ι (f ⟨a, left_mem_Icc.mpr hab.le⟩) := by
      simp
    change WithLp.toLp 2 (_, _) = c • WithLp.toLp 2 (_, _)
    rw [h1, h2]
    rfl
  have embed_inj : Function.Injective embed := by
    intro f₁ f₂ heq
    have hF : (weakTestEvalExt_memLp f₁).toLp (weakTestEvalExt f₁) =
        (weakTestEvalExt_memLp f₂).toLp (weakTestEvalExt f₂) := by
      have h' := congrArg (fun x : FH => (WithLp.ofLp x).1) heq
      exact h'
    have hae : ∀ᵐ s ∂μ, weakTestEvalExt (f₁ - f₂) s = 0 := by
      have hcoe : (weakTestEvalExt_memLp f₁).toLp (weakTestEvalExt f₁) =ᵐ[μ]
          (weakTestEvalExt_memLp f₂).toLp (weakTestEvalExt f₂) := by rw [hF]
      filter_upwards [hcoe, (weakTestEvalExt_memLp f₁).coeFn_toLp,
        (weakTestEvalExt_memLp f₂).coeFn_toLp] with s h12 h1 h2
      rw [weakTestEvalExt_sub, ← h1, ← h2, h12, sub_self]
    exact sub_eq_zero.mp (continuousOn_Icc_eq_zero_of_ae hab hae)
  let Φ_set : Set FH := {x | ∃ f : C(Set.Icc a b, V), IsWeakTest a b hab f ∧ x = embed f}
  let Φ : Submodule ℝ FH :=
    { carrier := Φ_set
      zero_mem' := ⟨0, isWeakTest_zero hab, embed_zero.symm⟩
      add_mem' := by
        rintro x y ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
        exact ⟨f₁ + f₂, isWeakTest_add hab hf₁ hf₂, (embed_add f₁ f₂).symm⟩
      smul_mem' := by
        rintro c x ⟨f, hf, rfl⟩
        exact ⟨c • f, isWeakTest_smul hab c hf, (embed_smul c f).symm⟩ }
  let unpack : Φ → C(Set.Icc a b, V) := fun φ => Classical.choose φ.2
  have hunpack_spec : ∀ φ : Φ, IsWeakTest a b hab (unpack φ) ∧ φ.1 = embed (unpack φ) :=
    fun φ => Classical.choose_spec φ.2
  have unpack_add : ∀ φ₁ φ₂ : Φ, unpack (φ₁ + φ₂) = unpack φ₁ + unpack φ₂ := by
    intro φ₁ φ₂
    apply embed_inj
    rw [← (hunpack_spec (φ₁ + φ₂)).2, embed_add, ← (hunpack_spec φ₁).2, ← (hunpack_spec φ₂).2]
    rfl
  have unpack_smul : ∀ (c : ℝ) (φ : Φ), unpack (c • φ) = c • unpack φ := by
    intro c φ
    apply embed_inj
    rw [← (hunpack_spec (c • φ)).2, embed_smul, ← (hunpack_spec φ).2]
    rfl
  let φ' : Φ → ℝ → V := fun φ s =>
    if s ∈ Set.Ioo a b then deriv (weakTestEvalExt (unpack φ)) s else 0
  have hφ'_witness : ∀ φ : Φ,
      ∃ g g' : ℝ → V, Continuous g' ∧ (∀ t : ℝ, HasDerivAt g (g' t) t) ∧
        (∀ t : Set.Icc a b, g t.1 = unpack φ t) ∧
        (∀ s ∈ Set.Ioo a b, φ' φ s = g' s) := by
    intro φ
    rcases (hunpack_spec φ).1 with ⟨_, g, g', hg'_cont, hg_deriv, hg_eq⟩
    refine ⟨g, g', hg'_cont, hg_deriv, hg_eq, fun s hs => ?_⟩
    have hev : weakTestEvalExt (unpack φ) =ᶠ[𝓝 s] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
      have hy_icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2.le⟩
      simp [weakTestEvalExt, hy_icc, hg_eq ⟨y, hy_icc⟩]
    have hderiv : HasDerivAt (weakTestEvalExt (unpack φ)) (g' s) s :=
      (hg_deriv s).congr_of_eventuallyEq hev
    dsimp [φ']
    split_ifs
    exact hderiv.deriv
  have hφ'_deriv_mem : ∀ (φ : Φ) (s : ℝ), s ∈ Set.Ioo a b →
      DifferentiableAt ℝ (weakTestEvalExt (unpack φ)) s := by
    intro φ s hs
    rcases hφ'_witness φ with ⟨g, g', _, hg_deriv, hg_eq, _⟩
    have hev : weakTestEvalExt (unpack φ) =ᶠ[𝓝 s] g := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
      have hy_icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2.le⟩
      simp [weakTestEvalExt, hy_icc, hg_eq ⟨y, hy_icc⟩]
    exact ((hg_deriv s).congr_of_eventuallyEq hev).differentiableAt
  have hφ'_add : ∀ φ₁ φ₂ : Φ, ∀ s : ℝ, φ' (φ₁ + φ₂) s = φ' φ₁ s + φ' φ₂ s := by
    intro φ₁ φ₂ s
    by_cases hs : s ∈ Set.Ioo a b
    · have hfn : weakTestEvalExt (unpack (φ₁ + φ₂)) =
          weakTestEvalExt (unpack φ₁) + weakTestEvalExt (unpack φ₂) := by
        ext t
        rw [unpack_add, weakTestEvalExt_add, Pi.add_apply]
      dsimp [φ']
      split_ifs
      rw [hfn]
      exact deriv_add (hφ'_deriv_mem φ₁ s hs) (hφ'_deriv_mem φ₂ s hs)
    · dsimp [φ']
      split_ifs
      simp
  have hφ'_smul : ∀ (c : ℝ) (φ : Φ) (s : ℝ), φ' (c • φ) s = c • φ' φ s := by
    intro c φ s
    by_cases hs : s ∈ Set.Ioo a b
    · have hfn : weakTestEvalExt (unpack (c • φ)) = c • weakTestEvalExt (unpack φ) := by
        ext t
        rw [unpack_smul, weakTestEvalExt_smul, Pi.smul_apply]
      dsimp [φ']
      split_ifs
      rw [hfn]
      exact deriv_const_smul c (hφ'_deriv_mem φ s hs)
    · dsimp [φ']
      split_ifs
      simp
  have hFH_norm_sq : ∀ x : FH,
      ‖(WithLp.ofLp x).1‖ ^ 2 + ‖(WithLp.ofLp x).2‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq x, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hF_norm_sq : ∀ u : F, ∫ s in Set.Icc a b, ‖u s‖ ^ 2 = ‖u‖ ^ 2 := by
    intro u
    rw [← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    exact (real_inner_self_eq_norm_sq (u s)).symm
  let i : Φ →L[ℝ] F :=
    let lm : Φ →ₗ[ℝ] F :=
      { toFun := fun φ => (WithLp.ofLp φ.1).1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    AddMonoidHomClass.continuous_of_bound lm 1 (fun φ => by
      have hsq : ‖(WithLp.ofLp φ.1).1‖ ^ 2 ≤ ‖φ.1‖ ^ 2 := by
        have hsum := hFH_norm_sq φ.1
        have hnn : 0 ≤ ‖(WithLp.ofLp φ.1).2‖ ^ 2 := sq_nonneg _
        linarith
      have hnorm : ‖lm φ‖ ≤ 1 * ‖φ‖ := by
        change ‖(WithLp.ofLp φ.1).1‖ ≤ 1 * ‖φ.1‖
        nlinarith [norm_nonneg (WithLp.ofLp φ.1).1, norm_nonneg φ.1]
      exact hnorm)
      |> fun hc => ⟨lm, hc⟩
  have hi_bound : ∀ φ : Φ, ‖i φ‖ ≤ 1 * ‖φ‖ := fun φ => by
    have hsq : ‖(WithLp.ofLp φ.1).1‖ ^ 2 ≤ ‖φ.1‖ ^ 2 := by
      have hsum := hFH_norm_sq φ.1
      have hnn : 0 ≤ ‖(WithLp.ofLp φ.1).2‖ ^ 2 := sq_nonneg _
      linarith
    change ‖(WithLp.ofLp φ.1).1‖ ≤ 1 * ‖φ.1‖
    nlinarith [norm_nonneg (WithLp.ofLp φ.1).1, norm_nonneg φ.1]
  have hi_eq : ∀ φ : Φ,
      i φ = (weakTestEvalExt_memLp (unpack φ)).toLp (weakTestEvalExt (unpack φ)) :=
    fun φ => by
      have h := congrArg (fun x : FH => (WithLp.ofLp x).1) (hunpack_spec φ).2
      exact h
  let E_int : Φ → F → ℝ → ℝ := fun φ u s =>
    - inner ℝ (ι (u s)) (ι (φ' φ s)) - (Ltilde (u s) + B s (u s)) (weakTestEvalExt (unpack φ) s)
  have hE_integrable : ∀ (φ : Φ) (u : F), IntegrableOn (E_int φ u) (Set.Icc a b) := by
    intro φ u
    rcases hφ'_witness φ with ⟨g, g', hg'_cont, _, hg_eq, hg'_eq⟩
    have hu_meas : AEStronglyMeasurable (u : ℝ → V) μ := Lp.aestronglyMeasurable u
    have hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b) :=
      (memLp_two_iff_integrable_sq_norm hu_meas).mp (Lp.memLp u)
    have hu_int : IntegrableOn (u : ℝ → V) (Set.Icc a b) :=
      integrableOn_of_sq_integrable hu_meas hu_sq
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hg'_cont.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (weakTestEvalExt_continuousOn (unpack φ))
    have hφ'_ae : φ' φ =ᵐ[μ] g' := by
      dsimp only [μ]
      rw [Filter.EventuallyEq, ← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hg'_eq s hs
    have h1_meas : AEStronglyMeasurable (fun s => - inner ℝ (ι (u s)) (ι (φ' φ s))) μ := by
      have hm : AEStronglyMeasurable (fun s => - inner ℝ (ι (u s)) (ι (g' s))) μ :=
        ((ι.continuous.comp_aestronglyMeasurable hu_meas).inner
          ((ι.continuous.comp hg'_cont).continuousOn.aestronglyMeasurable
            measurableSet_Icc)).neg
      refine hm.congr ?_
      filter_upwards [hφ'_ae] with s hs
      simp [hs]
    have h1_bound : ∀ᵐ s ∂μ, ‖- inner ℝ (ι (u s)) (ι (φ' φ s))‖ ≤ ‖ι‖ ^ 2 * C₁ * ‖u s‖ := by
      filter_upwards [hφ'_ae, ae_restrict_mem measurableSet_Icc] with s hs_eq hs_icc
      rw [hs_eq, norm_neg, Real.norm_eq_abs]
      calc |inner ℝ (ι (u s)) (ι (g' s))|
          ≤ ‖ι (u s)‖ * ‖ι (g' s)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖ι‖ * ‖u s‖) * (‖ι‖ * ‖g' s‖) :=
            mul_le_mul (ι.le_opNorm _) (ι.le_opNorm _) (norm_nonneg _) (by positivity)
        _ ≤ (‖ι‖ * ‖u s‖) * (‖ι‖ * C₁) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hC₁ s hs_icc) (norm_nonneg _)) (by positivity)
        _ = ‖ι‖ ^ 2 * C₁ * ‖u s‖ := by ring
    have h1_int : IntegrableOn (fun s => - inner ℝ (ι (u s)) (ι (φ' φ s))) (Set.Icc a b) :=
      (hu_int.norm.const_mul (‖ι‖ ^ 2 * C₁)).mono' h1_meas h1_bound
    have hw_meas : AEStronglyMeasurable (weakTestEvalExt (unpack φ)) μ :=
      (weakTestEvalExt_continuousOn (unpack φ)).aestronglyMeasurable measurableSet_Icc
    have h2_meas : AEStronglyMeasurable
        (fun s => (Ltilde (u s) + B s (u s)) (weakTestEvalExt (unpack φ) s)) μ := by
      have hB_app : AEStronglyMeasurable (fun s => B s (u s)) μ :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hB_meas.prodMk hu_meas)
      have hLB : AEStronglyMeasurable (fun s => Ltilde (u s) + B s (u s)) μ :=
        (Ltilde.continuous.comp_aestronglyMeasurable hu_meas).add hB_app
      exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hLB.prodMk hw_meas)
    have h2_bound : ∀ᵐ s ∂μ,
        ‖(Ltilde (u s) + B s (u s)) (weakTestEvalExt (unpack φ) s)‖ ≤
          (‖Ltilde‖ + c0 / 2) * C₂ * ‖u s‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs_icc
      have hB_le : ‖B s (u s)‖ ≤ (c0 / 2) * ‖u s‖ :=
        ((B s).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB_norm s hs_icc) (norm_nonneg _))
      calc ‖(Ltilde (u s) + B s (u s)) (weakTestEvalExt (unpack φ) s)‖
          ≤ ‖Ltilde (u s) + B s (u s)‖ * ‖weakTestEvalExt (unpack φ) s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Ltilde (u s)‖ + ‖B s (u s)‖) * C₂ :=
            mul_le_mul (norm_add_le _ _) (hC₂ s hs_icc) (norm_nonneg _) (by positivity)
        _ ≤ (‖Ltilde‖ * ‖u s‖ + (c0 / 2) * ‖u s‖) * C₂ :=
            mul_le_mul_of_nonneg_right (add_le_add (Ltilde.le_opNorm _) hB_le)
              (le_trans (norm_nonneg _) (hC₂ s hs_icc))
        _ = (‖Ltilde‖ + c0 / 2) * C₂ * ‖u s‖ := by ring
    have h2_int : IntegrableOn
        (fun s => (Ltilde (u s) + B s (u s)) (weakTestEvalExt (unpack φ) s)) (Set.Icc a b) :=
      (hu_int.norm.const_mul ((‖Ltilde‖ + c0 / 2) * C₂)).mono' h2_meas h2_bound
    exact h1_int.sub h2_int
  have hE_bound : ∀ φ : Φ, ∃ Mφ : ℝ, ∀ u : F, ‖∫ s in Set.Icc a b, E_int φ u s‖ ≤ Mφ * ‖u‖ := by
    intro φ
    rcases hφ'_witness φ with ⟨g, g', hg'_cont, _, hg_eq, hg'_eq⟩
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hg'_cont.continuousOn
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (weakTestEvalExt_continuousOn (unpack φ))
    have hC₁_nonneg : 0 ≤ C₁ := (norm_nonneg (g' a)).trans (hC₁ a (left_mem_Icc.mpr hab.le))
    have hC₂_nonneg : 0 ≤ C₂ :=
      (norm_nonneg (weakTestEvalExt (unpack φ) a)).trans (hC₂ a (left_mem_Icc.mpr hab.le))
    let Kφ := ‖ι‖ ^ 2 * C₁ + (‖Ltilde‖ + c0 / 2) * C₂
    refine ⟨Kφ * Real.sqrt (b - a), fun u => ?_⟩
    have hφ'_ae : φ' φ =ᵐ[μ] g' := by
      dsimp only [μ]
      rw [Filter.EventuallyEq, ← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hg'_eq s hs
    have h_ae_le : ∀ᵐ s ∂μ, ‖E_int φ u s‖ ≤ Kφ * ‖u s‖ := by
      filter_upwards [hφ'_ae, ae_restrict_mem measurableSet_Icc] with s hs_eq hs_icc
      have ht1 : |inner ℝ (ι (u s)) (ι (g' s))| ≤ ‖ι‖ ^ 2 * C₁ * ‖u s‖ := by
        calc |inner ℝ (ι (u s)) (ι (g' s))|
            ≤ ‖ι (u s)‖ * ‖ι (g' s)‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖ι‖ * ‖u s‖) * (‖ι‖ * C₁) :=
              mul_le_mul (ι.le_opNorm _)
                ((ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC₁ s hs_icc) (norm_nonneg _)))
                (norm_nonneg _) (by positivity)
          _ = ‖ι‖ ^ 2 * C₁ * ‖u s‖ := by ring
      have ht2 : |(Ltilde (u s) + B s (u s)) (weakTestEvalExt (unpack φ) s)| ≤
          (‖Ltilde‖ + c0 / 2) * C₂ * ‖u s‖ := by
        rw [← Real.norm_eq_abs]
        calc ‖(Ltilde (u s) + B s (u s)) (weakTestEvalExt (unpack φ) s)‖
            ≤ ‖Ltilde (u s) + B s (u s)‖ * C₂ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left (hC₂ s hs_icc) (norm_nonneg _))
          _ ≤ (‖Ltilde‖ * ‖u s‖ + (c0 / 2) * ‖u s‖) * C₂ :=
              mul_le_mul_of_nonneg_right
                ((norm_add_le _ _).trans (add_le_add (Ltilde.le_opNorm _)
                  (((B s).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (hB_norm s hs_icc) (norm_nonneg _)))))
                hC₂_nonneg
          _ = (‖Ltilde‖ + c0 / 2) * C₂ * ‖u s‖ := by ring
      dsimp only [E_int]
      rw [Real.norm_eq_abs, hs_eq]
      have hsub := abs_sub (- inner ℝ (ι (u s)) (ι (g' s)))
        ((Ltilde (u s) + B s (u s)) (weakTestEvalExt (unpack φ) s))
      rw [abs_neg] at hsub
      exact hsub.trans ((add_le_add ht1 ht2).trans_eq (by dsimp [Kφ]; ring))
    have hu_meas : AEStronglyMeasurable (u : ℝ → V) μ := Lp.aestronglyMeasurable u
    have hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b) :=
      (memLp_two_iff_integrable_sq_norm hu_meas).mp (Lp.memLp u)
    have hu_int : IntegrableOn (u : ℝ → V) (Set.Icc a b) :=
      integrableOn_of_sq_integrable hu_meas hu_sq
    have h_int_abs : ∫ s in Set.Icc a b, ‖E_int φ u s‖ ≤
        Kφ * ∫ s in Set.Icc a b, ‖u s‖ := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hE_integrable φ u).norm (hu_int.norm.const_mul Kφ) h_ae_le
    have h_cs : ∫ s in Set.Icc a b, ‖u s‖ ≤
        Real.sqrt (b - a) * ‖u‖ := by
      have h1_sq : IntegrableOn (fun _ : ℝ => (1 : ℝ) ^ 2) (Set.Icc a b) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hcs := integral_mul_le_sqrt_mul_sqrt measurableSet_Icc
        (continuousOn_const.aestronglyMeasurable measurableSet_Icc)
        hu_meas.norm h1_sq (by simpa using hu_sq)
      have h1_eval : ∫ _ in Set.Icc a b, (1 : ℝ) ^ 2 = b - a := by
        simp [hab.le]
      rw [h1_eval] at hcs
      have hsq_eval : ∫ s in Set.Icc a b, ‖u s‖ ^ 2 = ‖u‖ ^ 2 := hF_norm_sq u
      simp only [abs_one, one_mul, abs_norm] at hcs
      rw [hsq_eval, Real.sqrt_sq (norm_nonneg u)] at hcs
      exact hcs
    calc ‖∫ s in Set.Icc a b, E_int φ u s‖
        ≤ ∫ s in Set.Icc a b, ‖E_int φ u s‖ := norm_integral_le_integral_norm _
      _ ≤ Kφ * ∫ s in Set.Icc a b, ‖u s‖ := h_int_abs
      _ ≤ Kφ * (Real.sqrt (b - a) * ‖u‖) := mul_le_mul_of_nonneg_left h_cs (by positivity)
      _ = (Kφ * Real.sqrt (b - a)) * ‖u‖ := by ring
  let E_clm : Φ → F →L[ℝ] ℝ := fun φ =>
    let lm : F →ₗ[ℝ] ℝ :=
      { toFun := fun u => ∫ s in Set.Icc a b, E_int φ u s
        map_add' := fun u₁ u₂ => by
          have h_ae : E_int φ (u₁ + u₂) =ᵐ[μ] fun s => E_int φ u₁ s + E_int φ u₂ s := by
            filter_upwards [Lp.coeFn_add u₁ u₂] with s hs
            have hs' : ((u₁ : ℝ →ₘ[μ] V) + (u₂ : ℝ →ₘ[μ] V)) s = u₁ s + u₂ s := hs
            dsimp [E_int]
            rw [hs']
            simp only [map_add, inner_add_left, add_apply]
            ring
          rw [integral_congr_ae h_ae, integral_add (hE_integrable φ u₁) (hE_integrable φ u₂)]
        map_smul' := fun c u => by
          have h_ae : E_int φ (c • u) =ᵐ[μ] fun s => c * E_int φ u s := by
            filter_upwards [Lp.coeFn_smul c u] with s hs
            dsimp [E_int]
            rw [hs, Pi.smul_apply]
            simp only [map_smul, inner_smul_left, add_apply, smul_apply, smul_eq_mul,
              starRingEnd_apply, star_trivial]
            ring
          rw [integral_congr_ae h_ae, integral_const_mul]
          rfl }
    AddMonoidHomClass.continuous_of_bound lm (hE_bound φ).choose (hE_bound φ).choose_spec
      |> fun hc => ⟨lm, hc⟩
  let E : Φ →ₗ[ℝ] (F →L[ℝ] ℝ) :=
    { toFun := E_clm
      map_add' := fun φ₁ φ₂ => by
        ext u
        change ∫ s in Set.Icc a b, E_int (φ₁ + φ₂) u s =
          (∫ s in Set.Icc a b, E_int φ₁ u s) + ∫ s in Set.Icc a b, E_int φ₂ u s
        have heq : ∀ s, E_int (φ₁ + φ₂) u s = E_int φ₁ u s + E_int φ₂ u s := fun s => by
          dsimp [E_int]
          rw [hφ'_add φ₁ φ₂ s, unpack_add, weakTestEvalExt_add, map_add, inner_add_right,
            map_add]
          ring
        simp_rw [heq]
        exact integral_add (hE_integrable φ₁ u) (hE_integrable φ₂ u)
      map_smul' := fun c φ => by
        ext u
        change ∫ s in Set.Icc a b, E_int (c • φ) u s = c * ∫ s in Set.Icc a b, E_int φ u s
        have heq : ∀ s, E_int (c • φ) u s = c * E_int φ u s := fun s => by
          dsimp [E_int]
          rw [hφ'_smul c φ s, unpack_smul, weakTestEvalExt_smul, map_smul, inner_smul_right,
            map_smul, smul_eq_mul]
          ring
        simp_rw [heq]
        exact integral_const_mul _ _ }
  let α : ℝ := min (c0 / 2) (1 / 2)
  have hα : 0 < α := lt_min (half_pos hc0) (by norm_num)
  have hE_coerc : ∀ φ : Φ, α * ‖φ‖ ^ 2 ≤ E φ (i φ) := by
    intro φ
    rcases hφ'_witness φ with ⟨g, g', hg'_cont, hg_deriv, hg_eq, hg'_eq⟩
    rcases (hunpack_spec φ).1 with ⟨hfb, _⟩
    have hi_ae : (i φ : ℝ → V) =ᵐ[μ] weakTestEvalExt (unpack φ) := by
      rw [hi_eq]
      exact (weakTestEvalExt_memLp (unpack φ)).coeFn_toLp
    have hφ'_ae : φ' φ =ᵐ[μ] g' := by
      dsimp only [μ]
      rw [Filter.EventuallyEq, ← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hg'_eq s hs
    have h_ae : E_int φ (i φ) =ᵐ[μ]
        fun s => - inner ℝ (ι (g s)) (ι (g' s)) - Ltilde (g s) (g s) - B s (g s) (g s) := by
      filter_upwards [hi_ae, hφ'_ae, ae_restrict_mem measurableSet_Icc] with s h1 h2 hs_icc
      dsimp [E_int]
      have hw : weakTestEvalExt (unpack φ) s = g s := by
        simp [weakTestEvalExt, hs_icc, hg_eq ⟨s, hs_icc⟩]
      rw [h1, h2, hw]
      simp only [add_apply]
      ring
    have hE_eq : E φ (i φ) =
        ∫ s in Set.Icc a b,
          (- inner ℝ (ι (g s)) (ι (g' s)) + (- Ltilde (g s) (g s) - B s (g s) (g s))) := by
      change ∫ s in Set.Icc a b, E_int φ (i φ) s = _
      rw [integral_congr_ae h_ae]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      ring
    have h_deriv_term : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s => -((1 / 2 : ℝ) * ‖ι (g s)‖ ^ 2))
          (- inner ℝ (ι (g t)) (ι (g' t))) t := by
      intro t _
      have hg_ι : HasDerivAt (fun s => ι (g s)) (ι (g' t)) t :=
        ι.hasFDerivAt.comp_hasDerivAt t (hg_deriv t)
      have hsq := (hg_ι.inner ℝ hg_ι).const_mul (-(1 / 2 : ℝ))
      convert hsq using 1
      · ext s
        rw [real_inner_self_eq_norm_sq]
        ring
      · rw [real_inner_comm (ι (g' t)) (ι (g t))]
        ring
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
    have h_cont1 : ContinuousOn (fun s => - inner ℝ (ι (g s)) (ι (g' s))) (Set.Icc a b) :=
      ((ι.continuous.comp hg_cont).inner (ι.continuous.comp hg'_cont)).neg.continuousOn
    have h_int1 : IntegrableOn (fun s => - inner ℝ (ι (g s)) (ι (g' s))) (Set.Icc a b) :=
      h_cont1.integrableOn_Icc
    have h_int2 : IntegrableOn (fun s => - Ltilde (g s) (g s) - B s (g s) (g s)) (Set.Icc a b) := by
      have hLt : ContinuousOn (fun s => - Ltilde (g s) (g s)) (Set.Icc a b) :=
        ((Ltilde.continuous.comp hg_cont).clm_apply hg_cont).neg.continuousOn
      have hg_meas : AEStronglyMeasurable g μ :=
        hg_cont.continuousOn.aestronglyMeasurable measurableSet_Icc
      have hBg_meas : AEStronglyMeasurable (fun s => B s (g s)) μ :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hB_meas.prodMk hg_meas)
      have hm : AEStronglyMeasurable (fun s => B s (g s) (g s)) μ :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hBg_meas.prodMk hg_meas)
      obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
        hg_cont.continuousOn
      have hCg_nn : 0 ≤ Cg := (norm_nonneg (g a)).trans (hCg a (left_mem_Icc.mpr hab.le))
      have hb_int : IntegrableOn (fun s => B s (g s) (g s)) (Set.Icc a b) := by
        refine (integrableOn_const (C := (c0 / 2) * Cg ^ 2)
          (hs := measure_Icc_lt_top.ne)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs_icc
        calc ‖B s (g s) (g s)‖ ≤ ‖B s (g s)‖ * ‖g s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B s‖ * ‖g s‖) * ‖g s‖ :=
              mul_le_mul_of_nonneg_right ((B s).le_opNorm _) (norm_nonneg _)
          _ ≤ ((c0 / 2) * Cg) * Cg :=
              mul_le_mul
                (mul_le_mul (hB_norm s hs_icc) (hCg s hs_icc) (norm_nonneg _) (by positivity))
                (hCg s hs_icc) (norm_nonneg _) (by positivity)
          _ = (c0 / 2) * Cg ^ 2 := by ring
      exact hLt.integrableOn_Icc.sub hb_int
    have h_ftc : ∫ s in Set.Icc a b, (- inner ℝ (ι (g s)) (ι (g' s))) =
        (1 / 2 : ℝ) * ‖ι (unpack φ ⟨a, left_mem_Icc.mpr hab.le⟩)‖ ^ 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv_term
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr h_int1)]
      have hgb : g b = 0 := by
        rw [hg_eq ⟨b, right_mem_Icc.mpr hab.le⟩, hfb]
      have hga : g a = unpack φ ⟨a, left_mem_Icc.mpr hab.le⟩ :=
        hg_eq ⟨a, left_mem_Icc.mpr hab.le⟩
      rw [hgb, hga, map_zero, norm_zero]
      ring
    have h_coerc_lower : ∫ s in Set.Icc a b, (c0 / 2) * ‖g s‖ ^ 2 ≤
        ∫ s in Set.Icc a b, (- Ltilde (g s) (g s) - B s (g s) (g s)) := by
      have hl_int : IntegrableOn (fun s => (c0 / 2) * ‖g s‖ ^ 2) (Set.Icc a b) :=
        ((hg_cont.norm.pow 2).const_mul (c0 / 2)).continuousOn.integrableOn_Icc
      refine integral_mono_ae hl_int h_int2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs_icc
      have hc1 : c0 * ‖g s‖ ^ 2 ≤ - Ltilde (g s) (g s) := hcoerc (g s)
      have hc2 : B s (g s) (g s) ≤ (c0 / 2) * ‖g s‖ ^ 2 := by
        calc B s (g s) (g s) ≤ ‖B s (g s) (g s)‖ := le_abs_self _
          _ ≤ ‖B s (g s)‖ * ‖g s‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖B s‖ * ‖g s‖) * ‖g s‖ :=
              mul_le_mul_of_nonneg_right ((B s).le_opNorm _) (norm_nonneg _)
          _ ≤ ((c0 / 2) * ‖g s‖) * ‖g s‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hB_norm s hs_icc) (norm_nonneg _)) (norm_nonneg _)
          _ = (c0 / 2) * ‖g s‖ ^ 2 := by ring
      linarith
    have h_i_norm_sq : ∫ s in Set.Icc a b, ‖g s‖ ^ 2 = ‖i φ‖ ^ 2 := by
      rw [← hF_norm_sq (i φ)]
      refine integral_congr_ae ?_
      filter_upwards [hi_ae, ae_restrict_mem measurableSet_Icc] with s hs_eq hs_icc
      have hw : weakTestEvalExt (unpack φ) s = g s := by
        simp [weakTestEvalExt, hs_icc, hg_eq ⟨s, hs_icc⟩]
      rw [hs_eq, hw]
    rw [hE_eq, integral_add h_int1 h_int2, h_ftc]
    have hsum_norm : ‖i φ‖ ^ 2 + ‖ι (unpack φ ⟨a, left_mem_Icc.mpr hab.le⟩)‖ ^ 2 = ‖φ‖ ^ 2 := by
      have hsub := congrArg (fun x : FH => (WithLp.ofLp x).2) (hunpack_spec φ).2
      have h1 : (WithLp.ofLp φ.1).1 = i φ := rfl
      have h2 : (WithLp.ofLp φ.1).2 = ι (unpack φ ⟨a, left_mem_Icc.mpr hab.le⟩) := by
        simpa [embed] using hsub
      have hfh := hFH_norm_sq φ.1
      rw [h1, h2] at hfh
      exact hfh
    rw [integral_const_mul, h_i_norm_sq] at h_coerc_lower
    have hα1 : α ≤ c0 / 2 := min_le_left _ _
    have hα2 : α ≤ 1 / 2 := min_le_right _ _
    nlinarith [sq_nonneg ‖i φ‖, sq_nonneg ‖ι (unpack φ ⟨a, left_mem_Icc.mpr hab.le⟩)‖]
  let ℓ : Φ →L[ℝ] ℝ :=
    let lm : Φ →ₗ[ℝ] ℝ :=
      { toFun := fun φ => inner ℝ h (WithLp.ofLp φ.1).2
        map_add' := fun φ₁ φ₂ => by
          change inner ℝ h (WithLp.ofLp (φ₁.1 + φ₂.1)).2 = _
          have happ : (WithLp.ofLp (φ₁.1 + φ₂.1)).2 =
              (WithLp.ofLp φ₁.1).2 + (WithLp.ofLp φ₂.1).2 := rfl
          rw [happ, inner_add_right]
        map_smul' := fun c φ => by
          change inner ℝ h (WithLp.ofLp (c • φ.1)).2 = c * inner ℝ h (WithLp.ofLp φ.1).2
          have hsm : (WithLp.ofLp (c • φ.1)).2 = c • (WithLp.ofLp φ.1).2 := rfl
          rw [hsm, inner_smul_right] }
    AddMonoidHomClass.continuous_of_bound lm ‖h‖ (fun φ => by
      have h2 : ‖(WithLp.ofLp φ.1).2‖ ≤ ‖φ‖ := by
        have hsum := hFH_norm_sq φ.1
        change ‖(WithLp.ofLp φ.1).2‖ ≤ ‖φ.1‖
        nlinarith [sq_nonneg ‖(WithLp.ofLp φ.1).1‖,
          norm_nonneg (WithLp.ofLp φ.1).2, norm_nonneg φ.1]
      calc ‖inner ℝ h (WithLp.ofLp φ.1).2‖
          ≤ ‖h‖ * ‖(WithLp.ofLp φ.1).2‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h‖ * ‖φ‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      |> fun hc => ⟨lm, hc⟩
  obtain ⟨u, hu_eq, _⟩ := lions_projection i E zero_le_one hα hi_bound hE_coerc ℓ
  let u₀ : ℝ → V := u
  have hu_meas : AEStronglyMeasurable u₀ μ := Lp.aestronglyMeasurable u
  have hu_sq : IntegrableOn (fun s => ‖u₀ s‖ ^ 2) (Set.Icc a b) :=
    (memLp_two_iff_integrable_sq_norm hu_meas).mp (Lp.memLp u)
  refine ⟨u₀, hu_meas, hu_sq, fun v => ?_⟩
  let q : ℝ → ℝ := fun τ => (Ltilde (u₀ τ) + B τ (u₀ τ)) v
  have hq_int : IntegrableOn q (Set.Icc a b) := by
    have hu_int : IntegrableOn u₀ (Set.Icc a b) :=
      integrableOn_of_sq_integrable hu_meas hu_sq
    have hq_meas : AEStronglyMeasurable q μ := by
      have h1 : AEStronglyMeasurable (fun τ => Ltilde (u₀ τ) v) μ :=
        (((ContinuousLinearMap.apply ℝ ℝ v).comp Ltilde).continuous.comp_aestronglyMeasurable
          hu_meas)
      have hB_app : AEStronglyMeasurable (fun τ => B τ (u₀ τ)) μ :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hB_meas.prodMk hu_meas)
      have h2 : AEStronglyMeasurable (fun τ => B τ (u₀ τ) v) μ :=
        isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hB_app.prodMk aestronglyMeasurable_const)
      exact h1.add h2
    refine (hu_int.norm.const_mul (‖Ltilde‖ * ‖v‖ + (c0 / 2) * ‖v‖)).mono' hq_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    dsimp [q]
    calc ‖(Ltilde (u₀ τ) + B τ (u₀ τ)) v‖
        ≤ ‖Ltilde (u₀ τ) + B τ (u₀ τ)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖Ltilde‖ * ‖u₀ τ‖ + (c0 / 2) * ‖u₀ τ‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            ((norm_add_le _ _).trans (add_le_add (Ltilde.le_opNorm _)
              (((B τ).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hB_norm τ hτ) (norm_nonneg _)))))
            (norm_nonneg v)
      _ = (‖Ltilde‖ * ‖v‖ + (c0 / 2) * ‖v‖) * ‖u₀ τ‖ := by ring
  let F_res : ℝ → ℝ := fun s =>
    inner ℝ (ι (u₀ s)) (ι v) - inner ℝ h (ι v) - ∫ τ in a..s, q τ
  have hF_res_int : IntegrableOn F_res (Set.Icc a b) := by
    have hu_int : IntegrableOn u₀ (Set.Icc a b) :=
      integrableOn_of_sq_integrable hu_meas hu_sq
    have h1_int : IntegrableOn (fun s => inner ℝ (ι (u₀ s)) (ι v)) (Set.Icc a b) := by
      have hm : AEStronglyMeasurable (fun s => inner ℝ (ι (u₀ s)) (ι v)) μ :=
        (ι.continuous.comp_aestronglyMeasurable hu_meas).inner aestronglyMeasurable_const
      refine (hu_int.norm.const_mul (‖ι‖ * ‖ι v‖)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      rw [Real.norm_eq_abs]
      exact ((abs_real_inner_le_norm (ι (u₀ s)) (ι v)).trans
        (mul_le_mul_of_nonneg_right (ι.le_opNorm _) (norm_nonneg _))).trans_eq (by ring)
    have h2_int : IntegrableOn (fun _ : ℝ => inner ℝ h (ι v)) (Set.Icc a b) :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    have h3_int : IntegrableOn (fun s => ∫ τ in a..s, q τ) (Set.Icc a b) := by
      have hq_uicc : IntegrableOn q (Set.uIcc a b) volume := by
        rwa [Set.uIcc_of_le hab.le]
      have hcont : ContinuousOn (fun s => ∫ τ in a..s, q τ) (Set.Icc a b) := by
        rw [← Set.uIcc_of_le hab.le]
        exact intervalIntegral.continuousOn_primitive_interval hq_uicc
      exact hcont.integrableOn_Icc
    exact (h1_int.sub h2_int).sub h3_int
  have h_orth : ∀ f : ℝ → ℝ, Continuous f → ∫ s in Set.Icc a b, F_res s * f s = 0 := by
    intro f hf_cont
    let ψ : ℝ → ℝ := fun t => ∫ τ in b..t, f τ
    let g : ℝ → V := fun t => ψ t • v
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (f t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable b t)
        hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (f t • v) t := fun t =>
      (hψ_deriv t).smul_const v
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
    let fφ : C(Set.Icc a b, V) := ⟨fun t => g t.1, hg_cont.comp continuous_subtype_val⟩
    have hfφ_weak : IsWeakTest a b hab fφ := by
      refine ⟨?_, g, fun t => f t • v, hf_cont.smul continuous_const, hg_deriv, fun _ => rfl⟩
      change ψ b • v = 0
      simp [ψ]
    let φ : Φ := ⟨embed fφ, fφ, hfφ_weak, rfl⟩
    have hE_eq_l := hu_eq φ
    have h_fφ_unpack : unpack φ = fφ := by
      apply embed_inj
      exact (hunpack_spec φ).2.symm
    have hφ'_eq : ∀ᵐ s ∂μ, φ' φ s = f s • v := by
      change φ' φ =ᵐ[volume.restrict (Set.Icc a b)] fun s => f s • v
      rw [← restrict_Ioo_eq_restrict_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hev : weakTestEvalExt (unpack φ) =ᶠ[𝓝 s] g := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with y hy
        have hy_icc : y ∈ Set.Icc a b := ⟨hy.1.le, hy.2.le⟩
        simp [weakTestEvalExt, hy_icc, h_fφ_unpack, fφ]
      have hd : HasDerivAt (weakTestEvalExt (unpack φ)) (f s • v) s :=
        (hg_deriv s).congr_of_eventuallyEq hev
      dsimp [φ']
      split_ifs with h_mem
      · exact hd.deriv
      · exact absurd hs h_mem
    have h1_int : IntegrableOn (fun s => inner ℝ (ι (u₀ s)) (ι v) * f s) (Set.Icc a b) := by
      obtain ⟨Cf, hCf⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
        hf_cont.continuousOn
      have hu_int : IntegrableOn u₀ (Set.Icc a b) :=
        integrableOn_of_sq_integrable hu_meas hu_sq
      have hm : AEStronglyMeasurable (fun s => inner ℝ (ι (u₀ s)) (ι v) * f s) μ :=
        ((ι.continuous.comp_aestronglyMeasurable hu_meas).inner aestronglyMeasurable_const).mul
          (hf_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)
      refine (hu_int.norm.const_mul (‖ι‖ * ‖ι v‖ * Cf)).mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      calc |inner ℝ (ι (u₀ s)) (ι v)| * |f s|
          ≤ (‖ι‖ * ‖u₀ s‖ * ‖ι v‖) * Cf :=
            mul_le_mul ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (ι.le_opNorm _) (norm_nonneg _)))
              (hCf s hs) (abs_nonneg _) (by positivity)
        _ = ‖ι‖ * ‖ι v‖ * Cf * ‖u₀ s‖ := by ring
    have hE_calc : E φ u =
        (- ∫ s in Set.Icc a b, inner ℝ (ι (u₀ s)) (ι v) * f s) -
          (∫ s in Set.Icc a b, q s * ψ s) := by
      have h_ae : E_int φ u =ᵐ[μ]
          fun s => -(inner ℝ (ι (u₀ s)) (ι v) * f s) - q s * ψ s := by
        filter_upwards [hφ'_eq, ae_restrict_mem measurableSet_Icc] with s hs_eq hs_icc
        dsimp [E_int]
        have hw : weakTestEvalExt (unpack φ) s = ψ s • v := by
          simp [weakTestEvalExt, hs_icc, h_fφ_unpack, fφ, g]
        rw [hs_eq, hw, map_smul, inner_smul_right, map_smul, smul_eq_mul]
        dsimp [q]
        ring
      have h2_int : IntegrableOn (fun s => q s * ψ s) (Set.Icc a b) := by
        have hψ_cont : Continuous ψ :=
          continuous_iff_continuousAt.mpr fun t => (hψ_deriv t).continuousAt
        obtain ⟨Cψ, hCψ⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
          hψ_cont.continuousOn
        refine (hq_int.norm.const_mul Cψ).mono'
          (hq_int.aestronglyMeasurable.mul
            (hψ_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hCψ s hs) (abs_nonneg _)
      change ∫ s in Set.Icc a b, E_int φ u s = _
      have h1_neg : IntegrableOn (fun s => -(inner ℝ (ι (u₀ s)) (ι v) * f s)) (Set.Icc a b) :=
        h1_int.neg
      have hsp := integral_sub h1_neg h2_int
      rw [integral_congr_ae h_ae, hsp, integral_neg]
    have hl_calc : ℓ φ = - ∫ τ in Set.Icc a b, inner ℝ h (ι v) * f τ := by
      have h1 : ℓ φ = ψ a * inner ℝ h (ι v) := by
        change inner ℝ h (WithLp.ofLp (embed fφ)).2 = _
        change inner ℝ h (ι (fφ ⟨a, left_mem_Icc.mpr hab.le⟩)) = _
        change inner ℝ h (ι (ψ a • v)) = _
        rw [map_smul, inner_smul_right]
      rw [h1]
      dsimp [ψ]
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hab.le,
        ← integral_Icc_eq_integral_Ioc, mul_comm, mul_neg, ← integral_const_mul]
    have h_fubini : - ∫ s in Set.Icc a b, q s * ψ s =
        ∫ τ in Set.Icc a b, (∫ s in a..τ, q s) * f τ := by
      let K : ℝ → ℝ → ℝ := fun s τ => if s ≤ τ then q s * f τ else 0
      have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
        have hq_int_μ : Integrable q μ := hq_int
        have hf_int_μ : Integrable f μ := hf_cont.continuousOn.integrableOn_Icc
        have hprod_int : Integrable (fun p : ℝ × ℝ => q p.1 * f p.2) (μ.prod μ) :=
          hq_int_μ.mul_prod hf_int_μ
        have h_set_meas : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
          (isClosed_le continuous_fst continuous_snd).measurableSet
        have hK_eq : Function.uncurry K =
            {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p : ℝ × ℝ => q p.1 * f p.2) := by
          ext ⟨s, τ⟩
          dsimp [Function.uncurry, K]
          simp [Set.indicator_apply]
        rw [hK_eq]
        exact hprod_int.indicator h_set_meas
      have hswap := integral_integral_swap hK_int
      have hL_eq : ∫ s in Set.Icc a b, (∫ τ in Set.Icc a b, K s τ) =
          - ∫ s in Set.Icc a b, q s * ψ s := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        have hsub : Set.Icc s b ⊆ Set.Icc a b := fun τ hτ => ⟨le_trans hs.1 hτ.1, hτ.2⟩
        have h1 : ∫ τ in Set.Icc a b, K s τ = ∫ τ in Set.Icc s b, q s * f τ := by
          have hind : ∫ τ in Set.Icc a b, K s τ =
              ∫ τ in Set.Icc a b, (Set.Icc s b).indicator (fun τ => q s * f τ) τ := by
            refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
            by_cases hst : s ≤ τ
            · have hτ_mem : τ ∈ Set.Icc s b := ⟨hst, hτ.2⟩
              simp [K, hst, hτ_mem]
            · have hτ_nmem : τ ∉ Set.Icc s b := fun hm => hst hm.1
              simp [K, hst, hτ_nmem]
          rw [hind, setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_self_of_subset_right hsub]
        rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_symm b s]
        dsimp [ψ]
        ring
      have hR_eq : ∫ τ in Set.Icc a b, (∫ s in Set.Icc a b, K s τ) =
          ∫ τ in Set.Icc a b, (∫ s in a..τ, q s) * f τ := by
        refine setIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
        have hsub : Set.Icc a τ ⊆ Set.Icc a b := fun s hs => ⟨hs.1, le_trans hs.2 hτ.2⟩
        have h1 : ∫ s in Set.Icc a b, K s τ = ∫ s in Set.Icc a τ, q s * f τ := by
          have hind : ∫ s in Set.Icc a b, K s τ =
              ∫ s in Set.Icc a b, (Set.Icc a τ).indicator (fun s => q s * f τ) s := by
            refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
            by_cases hst : s ≤ τ
            · have hs_mem : s ∈ Set.Icc a τ := ⟨hs.1, hst⟩
              simp [K, hst, hs_mem]
            · have hs_nmem : s ∉ Set.Icc a τ := fun hm => hst hm.2
              simp [K, hst, hs_nmem]
          rw [hind, setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_self_of_subset_right hsub]
        rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.1,
          intervalIntegral.integral_mul_const]
      change ∫ s in Set.Icc a b, (∫ τ in Set.Icc a b, K s τ) =
        ∫ τ in Set.Icc a b, (∫ s in Set.Icc a b, K s τ) at hswap
      rw [hL_eq, hR_eq] at hswap
      exact hswap
    have h2_int : IntegrableOn (fun s => inner ℝ h (ι v) * f s) (Set.Icc a b) :=
      (hf_cont.const_mul _).continuousOn.integrableOn_Icc
    have h3_int : IntegrableOn (fun τ => (∫ s in a..τ, q s) * f τ) (Set.Icc a b) := by
      have hq_uicc : IntegrableOn q (Set.uIcc a b) volume := by
        rwa [Set.uIcc_of_le hab.le]
      have hcont : ContinuousOn (fun τ => ∫ s in a..τ, q s) (Set.Icc a b) := by
        rw [← Set.uIcc_of_le hab.le]
        exact intervalIntegral.continuousOn_primitive_interval hq_uicc
      exact (hcont.mul hf_cont.continuousOn).integrableOn_Icc
    have hsum_eq :
        (∫ s in Set.Icc a b, inner ℝ (ι (u₀ s)) (ι v) * f s) -
          (∫ τ in Set.Icc a b, (∫ s in a..τ, q s) * f τ) =
        ∫ τ in Set.Icc a b, inner ℝ h (ι v) * f τ := by
      have h1 : E φ u =
          -(∫ s in Set.Icc a b, inner ℝ (ι (u₀ s)) (ι v) * f s) +
            (∫ τ in Set.Icc a b, (∫ s in a..τ, q s) * f τ) := by
        linarith [hE_calc, h_fubini]
      linarith [hE_eq_l, hl_calc, h1]
    have h_diff_0 :
        ∫ s in Set.Icc a b,
          (inner ℝ (ι (u₀ s)) (ι v) * f s - inner ℝ h (ι v) * f s -
            (∫ τ in a..s, q τ) * f s) = 0 := by
      have h12_int : IntegrableOn
          (fun s => inner ℝ (ι (u₀ s)) (ι v) * f s - inner ℝ h (ι v) * f s)
          (Set.Icc a b) := h1_int.sub h2_int
      have hsp1 := integral_sub h12_int h3_int
      have hsp2 := integral_sub h1_int h2_int
      rw [hsp1, hsp2]
      linarith [hsum_eq]
    refine (setIntegral_congr_fun measurableSet_Icc fun s _ => ?_).trans h_diff_0
    dsimp [F_res]
    ring
  exact (continuous_mul_integral_eq_zero_ae hab hF_res_int h_orth).mono fun s hs => by
    change inner ℝ (ι (u₀ s)) (ι v) - inner ℝ h (ι v) - ∫ τ in a..s, q τ = 0 at hs
    linarith

private lemma mollify_sub_sq_integrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b ε₀ ε : ℝ} (hε : 0 < ε) (hε₀ : 0 < ε₀) (_hab' : a ≤ b - ε₀)
    {g : ℝ → E} (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc a b)))
    (hg_sq : IntegrableOn (fun s => ‖g s‖ ^ 2) (Set.Icc a b)) :
    IntegrableOn (fun s => ‖mollify a b ε g s - g s‖ ^ 2) (Set.Icc a (b - ε₀)) := by
  have hsub : Set.Icc a (b - ε₀) ⊆ Set.Icc a b := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hg_int : IntegrableOn g (Set.Icc a b) := integrableOn_of_sq_integrable hg_meas hg_sq
  have hm_cont := mollify_continuous hε hg_int
  have hm_meas : AEStronglyMeasurable (mollify a b ε g) (volume.restrict (Set.Icc a (b - ε₀))) :=
    hm_cont.continuousOn.aestronglyMeasurable measurableSet_Icc
  have hg_meas_sub : AEStronglyMeasurable g (volume.restrict (Set.Icc a (b - ε₀))) :=
    hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg_sq_sub : IntegrableOn (fun s => ‖g s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
    hg_sq.mono_set hsub
  have hm_sq : IntegrableOn (fun s => ‖mollify a b ε g s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
    (hm_cont.norm.pow 2).continuousOn.integrableOn_Icc
  have hdom : IntegrableOn (fun s => 2 * ‖mollify a b ε g s‖ ^ 2 + 2 * ‖g s‖ ^ 2)
      (Set.Icc a (b - ε₀)) := (hm_sq.const_mul 2).add (hg_sq_sub.const_mul 2)
  refine hdom.mono' ((hm_meas.sub hg_meas_sub).norm.pow 2) (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htr := norm_sub_le (mollify a b ε g s) (g s)
  nlinarith [sq_nonneg (‖mollify a b ε g s‖ - ‖g s‖),
    norm_nonneg (mollify a b ε g s - g s)]

private lemma continuous_rep_on_left_subinterval {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) {a b ε₀ : ℝ} (hε₀ : 0 < ε₀) (hab' : a < b - ε₀)
    {u : ℝ → V} {u' : ℝ → (V →L[ℝ] ℝ)} (c : V → ℝ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)))
    (hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b))
    (hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)))
    (hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b))
    (hweak : ∀ v : V, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      inner ℝ (ι (u s)) (ι v) = c v + ∫ τ in a..s, u' τ v) :
    ∃ uL : ℝ → H,
      ContinuousOn uL (Set.Icc a (b - ε₀)) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Icc a (b - ε₀))), uL s = ι (u s)) ∧
      (∀ (v : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a (b - ε₀) → t₂ ∈ Set.Icc a (b - ε₀) →
        inner ℝ (uL t₂) (ι v) - inner ℝ (uL t₁) (ι v) = ∫ s in t₁..t₂, u' s v) := by
  have hab : a ≤ b := by linarith
  have hL_pos : 0 < (b - ε₀) - a := sub_pos.mpr hab'
  have hu_int : IntegrableOn u (Set.Icc a b) := integrableOn_of_sq_integrable hu_meas hu_sq
  have hu'_int : IntegrableOn u' (Set.Icc a b) := integrableOn_of_sq_integrable hu'_meas hu'_sq
  have hpair_bound : ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → ε₁ ≤ ε₀ → 0 < ε₂ → ε₂ ≤ ε₀ →
      ∀ t ∈ Set.Icc a (b - ε₀),
        ((b - ε₀) - a) * ‖ι (mollify a b ε₁ u t) - ι (mollify a b ε₂ u t)‖ ^ 2 ≤
          ‖ι‖ ^ 2 * (∫ t₀ in Set.Icc a (b - ε₀), ‖mollify a b ε₁ u t₀ - mollify a b ε₂ u t₀‖ ^ 2) +
            2 * ((b - ε₀) - a) *
              Real.sqrt (∫ s in Set.Icc a (b - ε₀),
                ‖mollify a b ε₁ u' s - mollify a b ε₂ u' s‖ ^ 2) *
              Real.sqrt (∫ s in Set.Icc a (b - ε₀),
                ‖mollify a b ε₁ u s - mollify a b ε₂ u s‖ ^ 2) := by
    intro ε₁ ε₂ hε₁ hε₁_le hε₂ hε₂_le t ht
    let u₁ : ℝ → V := mollify a b ε₁ u
    let u₂ : ℝ → V := mollify a b ε₂ u
    let g₁ : ℝ → (V →L[ℝ] ℝ) := mollify a b ε₁ u'
    let g₂ : ℝ → (V →L[ℝ] ℝ) := mollify a b ε₂ u'
    let w : ℝ → V := fun s => u₁ s - u₂ s
    let du₁ : ℝ → V := fun s => ∫ r in Set.Icc a b, mollKernelEpsDeriv ε₁ (s - r) • u r
    let du₂ : ℝ → V := fun s => ∫ r in Set.Icc a b, mollKernelEpsDeriv ε₂ (s - r) • u r
    have hw_cont : Continuous w :=
      (mollify_continuous hε₁ hu_int).sub (mollify_continuous hε₂ hu_int)
    have hg_cont : Continuous (fun s => g₁ s - g₂ s) :=
      (mollify_continuous hε₁ hu'_int).sub (mollify_continuous hε₂ hu'_int)
    have hderiv_sq : ∀ s ∈ Set.Icc a (b - ε₀),
        HasDerivAt (fun r => ‖ι (w r)‖ ^ 2) (2 * ((g₁ s - g₂ s) (w s))) s := by
      intro s hs
      have hd1 : HasDerivAt u₁ (du₁ s) s := mollify_hasDerivAt hε₁ hu_int s
      have hd2 : HasDerivAt u₂ (du₂ s) s := mollify_hasDerivAt hε₂ hu_int s
      have hdw : HasDerivAt (fun r => ι (w r)) (ι (du₁ s - du₂ s)) s :=
        ι.hasFDerivAt.comp_hasDerivAt s (hd1.sub hd2)
      have hsq := hdw.inner ℝ hdw
      have hdual1 : hilbertDual ι (du₁ s) = g₁ s :=
        mollify_hilbertDual_eq_of_ae ι hε₀ hε₁ hε₁_le c hu_meas hu_sq hu'_meas hu'_sq hweak hs
      have hdual2 : hilbertDual ι (du₂ s) = g₂ s :=
        mollify_hilbertDual_eq_of_ae ι hε₀ hε₂ hε₂_le c hu_meas hu_sq hu'_meas hu'_sq hweak hs
      have hi1 : inner ℝ (ι (du₁ s)) (ι (w s)) = g₁ s (w s) := by
        have h1 := congrArg (fun φ : V →L[ℝ] ℝ => φ (w s)) hdual1
        simpa [hilbertDual] using h1
      have hi2 : inner ℝ (ι (du₂ s)) (ι (w s)) = g₂ s (w s) := by
        have h2 := congrArg (fun φ : V →L[ℝ] ℝ => φ (w s)) hdual2
        simpa [hilbertDual] using h2
      have h_prod : inner ℝ (ι (du₁ s - du₂ s)) (ι (w s)) = (g₁ s - g₂ s) (w s) := by
        rw [map_sub, inner_sub_left, hi1, hi2, sub_apply]
      have h_prod' : inner ℝ (ι (w s)) (ι (du₁ s - du₂ s)) = (g₁ s - g₂ s) (w s) :=
        (real_inner_comm _ _).trans h_prod
      have hinner_eq : inner ℝ (ι (w s)) (ι (du₁ s - du₂ s)) +
          inner ℝ (ι (du₁ s - du₂ s)) (ι (w s)) = 2 * ((g₁ s - g₂ s) (w s)) := by
        rw [h_prod', h_prod]
        ring
      convert hsq using 1
      · ext r
        exact (real_inner_self_eq_norm_sq _).symm
      · exact hinner_eq.symm
    have hint_rhs : Continuous (fun s => 2 * ((g₁ s - g₂ s) (w s))) :=
      continuous_const.mul (isBoundedBilinearMap_apply.continuous.comp (hg_cont.prodMk hw_cont))
    have hcs : ∫ s in Set.Icc a (b - ε₀), ‖g₁ s - g₂ s‖ * ‖w s‖ ≤
        Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖g₁ s - g₂ s‖ ^ 2) *
          Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖w s‖ ^ 2) := by
      have hg_sq : IntegrableOn (fun s => ‖g₁ s - g₂ s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
        (hg_cont.norm.pow 2).continuousOn.integrableOn_Icc
      have hw_sq : IntegrableOn (fun s => ‖w s‖ ^ 2) (Set.Icc a (b - ε₀)) :=
        (hw_cont.norm.pow 2).continuousOn.integrableOn_Icc
      have h1 := integral_mul_le_sqrt_mul_sqrt measurableSet_Icc
        (hg_cont.norm.continuousOn.aestronglyMeasurable measurableSet_Icc)
        (hw_cont.norm.continuousOn.aestronglyMeasurable measurableSet_Icc)
        hg_sq hw_sq
      simpa only [abs_norm] using h1
    have hpt_t0 : ∀ t₀ ∈ Set.Icc a (b - ε₀),
        ‖ι (w t)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖w t₀‖ ^ 2 +
          2 * Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖g₁ s - g₂ s‖ ^ 2) *
            Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖w s‖ ^ 2) := by
      intro t₀ ht₀
      have hderiv_uicc : ∀ s ∈ Set.uIcc t₀ t,
          HasDerivAt (fun r => ‖ι (w r)‖ ^ 2) (2 * ((g₁ s - g₂ s) (w s))) s := fun s hs =>
        hderiv_sq s (Set.uIcc_subset_Icc ht₀ ht hs)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uicc
        (hint_rhs.intervalIntegrable t₀ t)
      have habs : ‖ι (w t)‖ ^ 2 ≤ ‖ι (w t₀)‖ ^ 2 +
          ∫ s in Set.uIcc t₀ t, 2 * (‖g₁ s - g₂ s‖ * ‖w s‖) := by
        have h1 : ‖ι (w t)‖ ^ 2 - ‖ι (w t₀)‖ ^ 2 ≤
            |∫ s in t₀..t, 2 * ((g₁ s - g₂ s) (w s))| := by
          rw [← hftc]
          exact le_abs_self _
        have h2 : |∫ s in t₀..t, 2 * ((g₁ s - g₂ s) (w s))| ≤
            ∫ s in Set.uIcc t₀ t, ‖2 * ((g₁ s - g₂ s) (w s))‖ := by
          rcases le_total t₀ t with hle | hle
          · rw [Set.uIcc_of_le hle, integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le hle]
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (μ := volume)
                (f := fun s => 2 * ((g₁ s - g₂ s) (w s))) hle
          · rw [intervalIntegral.integral_symm t t₀, abs_neg, Set.uIcc_of_ge hle,
              integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (μ := volume)
                (f := fun s => 2 * ((g₁ s - g₂ s) (w s))) hle
        have h3 : ∫ s in Set.uIcc t₀ t, ‖2 * ((g₁ s - g₂ s) (w s))‖ ≤
            ∫ s in Set.uIcc t₀ t, 2 * (‖g₁ s - g₂ s‖ * ‖w s‖) := by
          refine setIntegral_mono_on ?_ ?_ measurableSet_uIcc fun s _ => ?_
          · exact hint_rhs.norm.continuousOn.integrableOn_uIcc
          · exact ((hg_cont.norm.mul hw_cont.norm).const_mul 2).continuousOn.integrableOn_Icc
          · rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
            exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
        linarith
      have hsub_uicc : Set.uIcc t₀ t ⊆ Set.Icc a (b - ε₀) := Set.uIcc_subset_Icc ht₀ ht
      have hmon : ∫ s in Set.uIcc t₀ t, 2 * (‖g₁ s - g₂ s‖ * ‖w s‖) ≤
          ∫ s in Set.Icc a (b - ε₀), 2 * (‖g₁ s - g₂ s‖ * ‖w s‖) := by
        refine setIntegral_mono_set
          (((hg_cont.norm.mul hw_cont.norm).const_mul 2).continuousOn.integrableOn_Icc)
          (ae_of_all _ fun s => by positivity) hsub_uicc.eventuallyLE
      have hi_le : ‖ι (w t₀)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖w t₀‖ ^ 2 := by
        have hnorm := ι.le_opNorm (w t₀)
        have hnn : 0 ≤ ‖ι‖ * ‖w t₀‖ := by positivity
        calc ‖ι (w t₀)‖ ^ 2 ≤ (‖ι‖ * ‖w t₀‖) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (ι (w t₀)), hnn]) hnorm
          _ = ‖ι‖ ^ 2 * ‖w t₀‖ ^ 2 := by ring
      rw [integral_const_mul] at habs hmon
      have hmon2 : 2 * ∫ s in Set.uIcc t₀ t, ‖g₁ s - g₂ s‖ * ‖w s‖ ≤
          2 * ∫ s in Set.Icc a (b - ε₀), ‖g₁ s - g₂ s‖ * ‖w s‖ := by
        simpa [integral_const_mul] using hmon
      nlinarith
    let Ctail : ℝ := 2 * Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖g₁ s - g₂ s‖ ^ 2) *
      Real.sqrt (∫ s in Set.Icc a (b - ε₀), ‖w s‖ ^ 2)
    have hint_t0 : ∫ _ in Set.Icc a (b - ε₀), ‖ι (w t)‖ ^ 2 ≤
        ∫ t₀ in Set.Icc a (b - ε₀), (‖ι‖ ^ 2 * ‖w t₀‖ ^ 2 + Ctail) := by
      refine integral_mono_ae (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_ ?_
      · exact ((hw_cont.norm.pow 2).const_mul (‖ι‖ ^ 2)).continuousOn.integrableOn_Icc.add
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t₀ ht₀
        exact hpt_t0 t₀ ht₀
    have hL_eval : ∫ _ in Set.Icc a (b - ε₀), ‖ι (w t)‖ ^ 2 =
        ((b - ε₀) - a) * ‖ι (w t)‖ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab'.le]
    have hCtail_eval : ∫ t₀ in Set.Icc a (b - ε₀), (‖ι‖ ^ 2 * ‖w t₀‖ ^ 2 + Ctail) =
        ‖ι‖ ^ 2 * (∫ t₀ in Set.Icc a (b - ε₀), ‖w t₀‖ ^ 2) + ((b - ε₀) - a) * Ctail := by
      have hi1 : IntegrableOn (fun t₀ => ‖ι‖ ^ 2 * ‖w t₀‖ ^ 2) (Set.Icc a (b - ε₀)) :=
        ((hw_cont.norm.pow 2).const_mul (‖ι‖ ^ 2)).continuousOn.integrableOn_Icc
      have hadd := integral_add hi1 (integrableOn_const (C := Ctail) (hs := measure_Icc_lt_top.ne))
      rw [hadd, integral_const_mul, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le hab'.le]
    rw [hL_eval, hCtail_eval] at hint_t0
    calc ((b - ε₀) - a) * ‖ι (mollify a b ε₁ u t) - ι (mollify a b ε₂ u t)‖ ^ 2
        = ((b - ε₀) - a) * ‖ι (w t)‖ ^ 2 := by rw [← map_sub]
      _ ≤ ‖ι‖ ^ 2 * (∫ t₀ in Set.Icc a (b - ε₀), ‖w t₀‖ ^ 2) + ((b - ε₀) - a) * Ctail := hint_t0
      _ = ‖ι‖ ^ 2 * (∫ t₀ in Set.Icc a (b - ε₀),
            ‖mollify a b ε₁ u t₀ - mollify a b ε₂ u t₀‖ ^ 2) +
          2 * ((b - ε₀) - a) *
            Real.sqrt (∫ s in Set.Icc a (b - ε₀),
              ‖mollify a b ε₁ u' s - mollify a b ε₂ u' s‖ ^ 2) *
            Real.sqrt (∫ s in Set.Icc a (b - ε₀),
              ‖mollify a b ε₁ u s - mollify a b ε₂ u s‖ ^ 2) := by
          dsimp [Ctail, g₁, g₂, w]
          ring
  let ε : ℕ → ℝ := fun n => min ε₀ (1 / ((n : ℝ) + 1))
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => lt_min hε₀ (by positivity)
  have hε_le : ∀ n : ℕ, ε n ≤ ε₀ := fun n => min_le_left _ _
  have hε_tend : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hε_pos⟩
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hm := tendsto_const_nhds (x := ε₀) |>.min hinv
    simpa [ε, min_eq_right hε₀.le] using hm
  have hL2_u : Tendsto (fun n : ℕ =>
      ∫ t in Set.Icc a (b - ε₀), ‖mollify a b (ε n) u t - u t‖ ^ 2) atTop (𝓝 0) :=
    (mollify_tendsto_l2 hε₀ hab'.le hu_meas hu_sq).comp hε_tend
  have hL2_u' : Tendsto (fun n : ℕ =>
      ∫ t in Set.Icc a (b - ε₀), ‖mollify a b (ε n) u' t - u' t‖ ^ 2) atTop (𝓝 0) :=
    (mollify_tendsto_l2 hε₀ hab'.le hu'_meas hu'_sq).comp hε_tend
  have hcauchy_unif : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∀ t ∈ Set.Icc a (b - ε₀),
        ‖ι (mollify a b (ε n) u t) - ι (mollify a b (ε m) u t)‖ ≤ η := by
    intro η hη
    let M : ℝ := (‖ι‖ ^ 2 / ((b - ε₀) - a)) * 4 + 8
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min 1 (η ^ 2 / M)
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL2_u δ hδ_pos
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL2_u' δ hδ_pos
    refine ⟨max N₁ N₂, fun n hn m hm t ht => ?_⟩
    have hn1 : ∫ s in Set.Icc a (b - ε₀), ‖mollify a b (ε n) u s - u s‖ ^ 2 < δ := by
      have h := hN₁ n (le_trans (le_max_left _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)] at h
      exact h
    have hm1 : ∫ s in Set.Icc a (b - ε₀), ‖mollify a b (ε m) u s - u s‖ ^ 2 < δ := by
      have h := hN₁ m (le_trans (le_max_left _ _) hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)] at h
      exact h
    have hn2 : ∫ s in Set.Icc a (b - ε₀), ‖mollify a b (ε n) u' s - u' s‖ ^ 2 < δ := by
      have h := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)] at h
      exact h
    have hm2 : ∫ s in Set.Icc a (b - ε₀), ‖mollify a b (ε m) u' s - u' s‖ ^ 2 < δ := by
      have h := hN₂ m (le_trans (le_max_right _ _) hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)] at h
      exact h
    have hl2_diff_u : ∫ s in Set.Icc a (b - ε₀),
        ‖mollify a b (ε n) u s - mollify a b (ε m) u s‖ ^ 2 ≤ 4 * δ := by
      have h_int_diff : IntegrableOn (fun s => ‖mollify a b (ε n) u s - mollify a b (ε m) u s‖ ^ 2)
          (Set.Icc a (b - ε₀)) :=
        (((mollify_continuous (hε_pos n) hu_int).sub
          (mollify_continuous (hε_pos m) hu_int)).norm.pow 2).continuousOn.integrableOn_Icc
      have h_sq_n : IntegrableOn (fun s => ‖mollify a b (ε n) u s - u s‖ ^ 2)
          (Set.Icc a (b - ε₀)) :=
        mollify_sub_sq_integrableOn (hε_pos n) hε₀ hab'.le hu_meas hu_sq
      have h_sq_m : IntegrableOn (fun s => ‖mollify a b (ε m) u s - u s‖ ^ 2)
          (Set.Icc a (b - ε₀)) :=
        mollify_sub_sq_integrableOn (hε_pos m) hε₀ hab'.le hu_meas hu_sq
      have hpt : ∀ s : ℝ, ‖mollify a b (ε n) u s - mollify a b (ε m) u s‖ ^ 2 ≤
          2 * ‖mollify a b (ε n) u s - u s‖ ^ 2 + 2 * ‖mollify a b (ε m) u s - u s‖ ^ 2 := by
        intro s
        have htr := norm_sub_le (mollify a b (ε n) u s - u s) (mollify a b (ε m) u s - u s)
        rw [sub_sub_sub_cancel_right] at htr
        nlinarith [sq_nonneg (‖mollify a b (ε n) u s - u s‖ - ‖mollify a b (ε m) u s - u s‖),
          norm_nonneg (mollify a b (ε n) u s - mollify a b (ε m) u s)]
      have hmono := integral_mono h_int_diff ((h_sq_n.const_mul 2).add (h_sq_m.const_mul 2)) hpt
      simp only [Pi.add_apply] at hmono
      rw [integral_add (h_sq_n.const_mul 2) (h_sq_m.const_mul 2), integral_const_mul,
        integral_const_mul] at hmono
      linarith
    have hl2_diff_u' : ∫ s in Set.Icc a (b - ε₀),
        ‖mollify a b (ε n) u' s - mollify a b (ε m) u' s‖ ^ 2 ≤ 4 * δ := by
      have h_int_diff : IntegrableOn
          (fun s => ‖mollify a b (ε n) u' s - mollify a b (ε m) u' s‖ ^ 2)
          (Set.Icc a (b - ε₀)) :=
        (((mollify_continuous (hε_pos n) hu'_int).sub
          (mollify_continuous (hε_pos m) hu'_int)).norm.pow 2).continuousOn.integrableOn_Icc
      have h_sq_n : IntegrableOn (fun s => ‖mollify a b (ε n) u' s - u' s‖ ^ 2)
          (Set.Icc a (b - ε₀)) :=
        mollify_sub_sq_integrableOn (hε_pos n) hε₀ hab'.le hu'_meas hu'_sq
      have h_sq_m : IntegrableOn (fun s => ‖mollify a b (ε m) u' s - u' s‖ ^ 2)
          (Set.Icc a (b - ε₀)) :=
        mollify_sub_sq_integrableOn (hε_pos m) hε₀ hab'.le hu'_meas hu'_sq
      have hpt : ∀ s : ℝ, ‖mollify a b (ε n) u' s - mollify a b (ε m) u' s‖ ^ 2 ≤
          2 * ‖mollify a b (ε n) u' s - u' s‖ ^ 2 + 2 * ‖mollify a b (ε m) u' s - u' s‖ ^ 2 := by
        intro s
        have htr := norm_sub_le (mollify a b (ε n) u' s - u' s) (mollify a b (ε m) u' s - u' s)
        rw [sub_sub_sub_cancel_right] at htr
        nlinarith [sq_nonneg (‖mollify a b (ε n) u' s - u' s‖ - ‖mollify a b (ε m) u' s - u' s‖),
          norm_nonneg (mollify a b (ε n) u' s - mollify a b (ε m) u' s)]
      have hmono := integral_mono h_int_diff ((h_sq_n.const_mul 2).add (h_sq_m.const_mul 2)) hpt
      simp only [Pi.add_apply] at hmono
      rw [integral_add (h_sq_n.const_mul 2) (h_sq_m.const_mul 2), integral_const_mul,
        integral_const_mul] at hmono
      linarith
    have hpb := hpair_bound (hε_pos n) (hε_le n) (hε_pos m) (hε_le m) t ht
    have hsqrt_prod :
        Real.sqrt (∫ s in Set.Icc a (b - ε₀),
          ‖mollify a b (ε n) u' s - mollify a b (ε m) u' s‖ ^ 2) *
          Real.sqrt (∫ s in Set.Icc a (b - ε₀),
            ‖mollify a b (ε n) u s - mollify a b (ε m) u s‖ ^ 2) ≤ 4 * δ := by
      have h1 := Real.sqrt_le_sqrt hl2_diff_u'
      have h2 := Real.sqrt_le_sqrt hl2_diff_u
      calc Real.sqrt _ * Real.sqrt _
          ≤ Real.sqrt (4 * δ) * Real.sqrt (4 * δ) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 4 * δ := by rw [← Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
    have hbound1 : ((b - ε₀) - a) * ‖ι (mollify a b (ε n) u t) - ι (mollify a b (ε m) u t)‖ ^ 2 ≤
        ‖ι‖ ^ 2 * (4 * δ) + 2 * ((b - ε₀) - a) * (4 * δ) := by
      calc ((b - ε₀) - a) * ‖ι (mollify a b (ε n) u t) - ι (mollify a b (ε m) u t)‖ ^ 2
          ≤ ‖ι‖ ^ 2 * (∫ t₀ in Set.Icc a (b - ε₀),
              ‖mollify a b (ε n) u t₀ - mollify a b (ε m) u t₀‖ ^ 2) +
            2 * ((b - ε₀) - a) *
              (Real.sqrt (∫ s in Set.Icc a (b - ε₀),
                ‖mollify a b (ε n) u' s - mollify a b (ε m) u' s‖ ^ 2) *
                Real.sqrt (∫ s in Set.Icc a (b - ε₀),
                  ‖mollify a b (ε n) u s - mollify a b (ε m) u s‖ ^ 2)) := by
            simpa only [mul_assoc] using hpb
        _ ≤ ‖ι‖ ^ 2 * (4 * δ) + 2 * ((b - ε₀) - a) * (4 * δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hl2_diff_u (sq_nonneg ‖ι‖))
              (mul_le_mul_of_nonneg_left hsqrt_prod (by positivity : 0 ≤ 2 * ((b - ε₀) - a)))
    have hbound2 : ‖ι (mollify a b (ε n) u t) - ι (mollify a b (ε m) u t)‖ ^ 2 ≤ M * δ := by
      calc ‖ι (mollify a b (ε n) u t) - ι (mollify a b (ε m) u t)‖ ^ 2
          = (((b - ε₀) - a) *
              ‖ι (mollify a b (ε n) u t) - ι (mollify a b (ε m) u t)‖ ^ 2) / ((b - ε₀) - a) := by
            field_simp [hL_pos.ne']
        _ ≤ (‖ι‖ ^ 2 * (4 * δ) + 2 * ((b - ε₀) - a) * (4 * δ)) / ((b - ε₀) - a) :=
            div_le_div_of_nonneg_right hbound1 hL_pos.le
        _ = M * δ := by
            dsimp [M]
            field_simp [hL_pos.ne']
            ring
    have hMδ : M * δ ≤ η ^ 2 := by
      have hle : δ ≤ η ^ 2 / M := min_le_right _ _
      calc M * δ ≤ M * (η ^ 2 / M) := mul_le_mul_of_nonneg_left hle hM_pos.le
        _ = η ^ 2 := by field_simp [hM_pos.ne']
    nlinarith [norm_nonneg (ι (mollify a b (ε n) u t) - ι (mollify a b (ε m) u t))]
  have hpt_conv : ∀ t ∈ Set.Icc a (b - ε₀),
      ∃ y : H, Tendsto (fun n : ℕ => ι (mollify a b (ε n) u t)) atTop (𝓝 y) := by
    intro t ht
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun η hη => ?_)
    obtain ⟨N, hN⟩ := hcauchy_unif (η / 2) (half_pos hη)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hN n hn m hm t ht) (half_lt_self hη)
  let uL : ℝ → H := fun t =>
    if ht : t ∈ Set.Icc a (b - ε₀) then Classical.choose (hpt_conv t ht) else 0
  have huL_tend : ∀ t ∈ Set.Icc a (b - ε₀),
      Tendsto (fun n : ℕ => ι (mollify a b (ε n) u t)) atTop (𝓝 (uL t)) := by
    intro t ht
    dsimp [uL]
    split_ifs
    exact Classical.choose_spec (hpt_conv t ht)
  have huL_unif : TendstoUniformlyOn (fun n t => ι (mollify a b (ε n) u t)) uL atTop
      (Set.Icc a (b - ε₀)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨N, hN⟩ := hcauchy_unif (η / 2) (half_pos hη)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn t ht
    have h_dist_m : ∀ m ≥ N,
        dist (ι (mollify a b (ε m) u t)) (ι (mollify a b (ε n) u t)) ≤ η / 2 := by
      intro m hm
      rw [dist_eq_norm]
      exact hN m hm n hn t ht
    have h_le : dist (uL t) (ι (mollify a b (ε n) u t)) ≤ η / 2 := by
      refine le_of_tendsto ((huL_tend t ht).dist tendsto_const_nhds) ?_
      filter_upwards [Filter.eventually_ge_atTop N] with m hm
      exact h_dist_m m hm
    exact lt_of_le_of_lt h_le (half_lt_self hη)
  have huL_cont : ContinuousOn uL (Set.Icc a (b - ε₀)) := by
    refine huL_unif.continuousOn (Frequently.of_forall fun n => ?_)
    exact (ι.continuous.comp (mollify_continuous (hε_pos n) hu_int)).continuousOn
  have hsub_icc : Set.Icc a (b - ε₀) ⊆ Set.Icc a b :=
    fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have huL_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a (b - ε₀))), uL s = ι (u s) := by
    have h_int_uL : IntegrableOn (fun s => ‖uL s - ι (u s)‖ ^ 2) (Set.Icc a (b - ε₀)) := by
      have hu_meas_sub := hu_meas.mono_measure (Measure.restrict_mono hsub_icc le_rfl)
      have hu_sq_sub := hu_sq.mono_set hsub_icc
      have huL_meas : AEStronglyMeasurable uL (volume.restrict (Set.Icc a (b - ε₀))) :=
        huL_cont.aestronglyMeasurable measurableSet_Icc
      obtain ⟨CuL, hCuL⟩ := (isCompact_Icc (a := a) (b := b - ε₀)).exists_bound_of_continuousOn
        huL_cont
      have hdom : IntegrableOn (fun s => 2 * CuL ^ 2 + 2 * (‖ι‖ ^ 2 * ‖u s‖ ^ 2))
          (Set.Icc a (b - ε₀)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
          ((hu_sq_sub.const_mul (‖ι‖ ^ 2)).const_mul 2)
      refine hdom.mono'
        ((huL_meas.sub (ι.continuous.comp_aestronglyMeasurable hu_meas_sub)).norm.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := norm_sub_le (uL s) (ι (u s))
      have h2 : ‖uL s‖ ≤ CuL := hCuL s hs
      have h3 : ‖ι (u s)‖ ≤ ‖ι‖ * ‖u s‖ := ι.le_opNorm _
      have h2sq : ‖uL s‖ ^ 2 ≤ CuL ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (uL s), h2]) h2
      have h3sq : ‖ι (u s)‖ ^ 2 ≤ ‖ι‖ ^ 2 * ‖u s‖ ^ 2 := by
        have hnn : 0 ≤ ‖ι‖ * ‖u s‖ := by positivity
        calc ‖ι (u s)‖ ^ 2 ≤ (‖ι‖ * ‖u s‖) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (ι (u s)), hnn]) h3
          _ = ‖ι‖ ^ 2 * ‖u s‖ ^ 2 := by ring
      nlinarith [sq_nonneg (‖uL s‖ - ‖ι (u s)‖), norm_nonneg (uL s - ι (u s))]
    have hzero_int : ∫ s in Set.Icc a (b - ε₀), ‖uL s - ι (u s)‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      rw [zero_add]
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp huL_unif)
        (Real.sqrt (δ / (4 * ((b - ε₀) - a)))) (by positivity))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL2_u
        (δ / (4 * (‖ι‖ ^ 2 + 1))) (by positivity)
      let n := max N₁ N₂
      have hn1 : ∀ t ∈ Set.Icc a (b - ε₀),
          dist (uL t) (ι (mollify a b (ε n) u t)) < Real.sqrt (δ / (4 * ((b - ε₀) - a))) :=
        fun t ht => hN₁ n (le_max_left _ _) t ht
      have hn2 : ∫ t in Set.Icc a (b - ε₀), ‖mollify a b (ε n) u t - u t‖ ^ 2 <
          δ / (4 * (‖ι‖ ^ 2 + 1)) := by
        have h := hN₂ n (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)] at h
        exact h
      have h_unif_sq : ∫ s in Set.Icc a (b - ε₀), ‖uL s - ι (mollify a b (ε n) u s)‖ ^ 2 ≤
          δ / 4 := by
        have hdom_const : IntegrableOn (fun _ : ℝ => δ / (4 * ((b - ε₀) - a)))
            (Set.Icc a (b - ε₀)) := integrableOn_const (hs := measure_Icc_lt_top.ne)
        have hm_n : IntegrableOn (fun s => ‖uL s - ι (mollify a b (ε n) u s)‖ ^ 2)
            (Set.Icc a (b - ε₀)) :=
          ((huL_cont.sub (ι.continuous.comp
            (mollify_continuous (hε_pos n) hu_int)).continuousOn).norm.pow
            2).integrableOn_Icc
        have hmono : ∫ s in Set.Icc a (b - ε₀), ‖uL s - ι (mollify a b (ε n) u s)‖ ^ 2 ≤
            ∫ _ in Set.Icc a (b - ε₀), δ / (4 * ((b - ε₀) - a)) := by
          refine integral_mono_ae hm_n hdom_const ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have hlt := (hn1 s hs).le
          rw [dist_eq_norm] at hlt
          calc ‖uL s - ι (mollify a b (ε n) u s)‖ ^ 2
              ≤ (Real.sqrt (δ / (4 * ((b - ε₀) - a)))) ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg (uL s - ι (mollify a b (ε n) u s)),
                  Real.sqrt_nonneg (δ / (4 * ((b - ε₀) - a)))]) hlt
            _ = δ / (4 * ((b - ε₀) - a)) := Real.sq_sqrt (by positivity)
        have heval : ∫ _ in Set.Icc a (b - ε₀), δ / (4 * ((b - ε₀) - a)) = δ / 4 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab'.le]
          field_simp [hL_pos.ne']
        linarith
      have hm_diff : IntegrableOn (fun s => ‖mollify a b (ε n) u s - u s‖ ^ 2)
          (Set.Icc a (b - ε₀)) :=
        mollify_sub_sq_integrableOn (hε_pos n) hε₀ hab'.le hu_meas hu_sq
      have hu_meas_sub := hu_meas.mono_measure (Measure.restrict_mono hsub_icc le_rfl)
      have hm_ι : IntegrableOn (fun s => ‖ι (mollify a b (ε n) u s) - ι (u s)‖ ^ 2)
          (Set.Icc a (b - ε₀)) := by
        refine (hm_diff.const_mul (‖ι‖ ^ 2)).mono' ?_ (ae_of_all _ fun s => ?_)
        · exact (((ι.continuous.comp
            (mollify_continuous (hε_pos n) hu_int)).continuousOn.aestronglyMeasurable
            measurableSet_Icc).sub (ι.continuous.comp_aestronglyMeasurable hu_meas_sub)).norm.pow
            2
        · rw [Real.norm_of_nonneg (sq_nonneg _), ← map_sub]
          have hle := ι.le_opNorm (mollify a b (ε n) u s - u s)
          have hnn : 0 ≤ ‖ι‖ * ‖mollify a b (ε n) u s - u s‖ := by positivity
          calc ‖ι (mollify a b (ε n) u s - u s)‖ ^ 2
              ≤ (‖ι‖ * ‖mollify a b (ε n) u s - u s‖) ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg (ι (mollify a b (ε n) u s - u s)), hnn]) hle
            _ = ‖ι‖ ^ 2 * ‖mollify a b (ε n) u s - u s‖ ^ 2 := by ring
      have h_ι_sq : ∫ s in Set.Icc a (b - ε₀), ‖ι (mollify a b (ε n) u s) - ι (u s)‖ ^ 2 ≤
          ‖ι‖ ^ 2 * ∫ s in Set.Icc a (b - ε₀), ‖mollify a b (ε n) u s - u s‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_mono hm_ι (hm_diff.const_mul (‖ι‖ ^ 2)) fun s => ?_
        rw [← map_sub]
        have hle := ι.le_opNorm (mollify a b (ε n) u s - u s)
        have hnn : 0 ≤ ‖ι‖ * ‖mollify a b (ε n) u s - u s‖ := by positivity
        calc ‖ι (mollify a b (ε n) u s - u s)‖ ^ 2
            ≤ (‖ι‖ * ‖mollify a b (ε n) u s - u s‖) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg (ι (mollify a b (ε n) u s - u s)), hnn]) hle
          _ = ‖ι‖ ^ 2 * ‖mollify a b (ε n) u s - u s‖ ^ 2 := by ring
      have h_ι_sq_bound : ‖ι‖ ^ 2 * ∫ s in Set.Icc a (b - ε₀), ‖mollify a b (ε n) u s - u s‖ ^ 2 ≤
          δ / 4 := by
        have hle1 : ‖ι‖ ^ 2 * ∫ s in Set.Icc a (b - ε₀), ‖mollify a b (ε n) u s - u s‖ ^ 2 ≤
            ‖ι‖ ^ 2 * (δ / (4 * (‖ι‖ ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hn2.le (sq_nonneg _)
        have hle2 : ‖ι‖ ^ 2 * (δ / (4 * (‖ι‖ ^ 2 + 1))) ≤ δ / 4 := by
          have hpos : 0 < ‖ι‖ ^ 2 + 1 := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [sq_nonneg ‖ι‖]
        linarith
      have hpt_comb : ∀ s : ℝ, ‖uL s - ι (u s)‖ ^ 2 ≤
          2 * ‖uL s - ι (mollify a b (ε n) u s)‖ ^ 2 +
            2 * ‖ι (mollify a b (ε n) u s) - ι (u s)‖ ^ 2 := by
        intro s
        have htr := norm_sub_le (uL s - ι (mollify a b (ε n) u s))
          (ι (u s) - ι (mollify a b (ε n) u s))
        rw [sub_sub_sub_cancel_right] at htr
        have hsym : ‖ι (u s) - ι (mollify a b (ε n) u s)‖ =
            ‖ι (mollify a b (ε n) u s) - ι (u s)‖ := norm_sub_rev _ _
        rw [hsym] at htr
        nlinarith [sq_nonneg (‖uL s - ι (mollify a b (ε n) u s)‖ -
          ‖ι (mollify a b (ε n) u s) - ι (u s)‖), norm_nonneg (uL s - ι (u s))]
      have hm_n : IntegrableOn (fun s => ‖uL s - ι (mollify a b (ε n) u s)‖ ^ 2)
          (Set.Icc a (b - ε₀)) :=
        ((huL_cont.sub (ι.continuous.comp
          (mollify_continuous (hε_pos n) hu_int)).continuousOn).norm.pow 2).integrableOn_Icc
      have hint_comb := integral_mono h_int_uL ((hm_n.const_mul 2).add (hm_ι.const_mul 2)) hpt_comb
      simp only [Pi.add_apply] at hint_comb
      rw [integral_add (hm_n.const_mul 2) (hm_ι.const_mul 2), integral_const_mul,
        integral_const_mul] at hint_comb
      linarith
    have hae_sq : ∀ᵐ s ∂(volume.restrict (Set.Icc a (b - ε₀))),
        ‖uL s - ι (u s)‖ ^ 2 = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ h_int_uL).mp hzero_int
      exact ae_of_all _ fun _ => sq_nonneg _
    exact hae_sq.mono fun s hs => sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))
  refine ⟨uL, huL_cont, huL_ae, fun v t₁ t₂ ht₁ ht₂ => ?_⟩
  have hsub_icc : Set.Icc a (b - ε₀) ⊆ Set.Icc a b :=
    fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have h_ae_v : ∀ᵐ s ∂(volume.restrict (Set.Icc a (b - ε₀))),
      inner ℝ (uL s) (ι v) = c v + ∫ τ in a..s, u' τ v := by
    have hweak_sub := (hweak v).filter_mono (ae_mono (Measure.restrict_mono hsub_icc le_rfl))
    filter_upwards [huL_ae, hweak_sub] with s hs_eq hs_w
    rw [hs_eq, hs_w]
  let evV : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hg_int : IntegrableOn (fun τ => u' τ v) (Set.Icc a b) := evV.integrable_comp hu'_int
  have h_cont_int : ContinuousOn (fun s => ∫ τ in a..s, u' τ v) (Set.Icc a (b - ε₀)) := by
    have huicc : IntegrableOn (fun τ => u' τ v) (Set.uIcc a b) volume := by
      rwa [Set.uIcc_of_le hab]
    have hc := intervalIntegral.continuousOn_primitive_interval huicc
    rw [Set.uIcc_of_le hab] at hc
    exact hc.mono hsub_icc
  have h_cont_diff : ContinuousOn (fun s => inner ℝ (uL s) (ι v) - c v - ∫ τ in a..s, u' τ v)
      (Set.Icc a (b - ε₀)) :=
    ((huL_cont.inner continuousOn_const).sub continuousOn_const).sub h_cont_int
  let F_c : C(Set.Icc a (b - ε₀), ℝ) :=
    ⟨fun s => inner ℝ (uL s.1) (ι v) - c v - ∫ τ in a..s.1, u' τ v,
      continuousOn_iff_continuous_domRestrict.mp h_cont_diff⟩
  have hFc_zero : F_c = 0 := by
    refine continuousOn_Icc_eq_zero_of_ae hab' ?_
    filter_upwards [h_ae_v, ae_restrict_mem measurableSet_Icc] with s hs_eq hs_icc
    dsimp [weakTestEvalExt]
    split_ifs
    exact sub_eq_zero.mpr (by linarith)
  have hpt_eq : ∀ s ∈ Set.Icc a (b - ε₀), inner ℝ (uL s) (ι v) = c v + ∫ τ in a..s, u' τ v := by
    intro s hs
    have h0 := congrArg (fun f : C(Set.Icc a (b - ε₀), ℝ) => f ⟨s, hs⟩) hFc_zero
    change inner ℝ (uL s) (ι v) - c v - ∫ τ in a..s, u' τ v = 0 at h0
    linarith
  rw [hpt_eq t₂ ht₂, hpt_eq t₁ ht₁]
  have hii : ∀ x ∈ Set.Icc a (b - ε₀), IntervalIntegrable (fun τ => u' τ v) volume a x := by
    intro x hx
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_int).mono_set
      (by rw [Set.uIcc_of_le hab]
          exact Set.uIcc_subset_Icc (left_mem_Icc.mpr hab) (hsub_icc hx))
  have hii_12 : IntervalIntegrable (fun τ => u' τ v) volume t₁ t₂ :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg_int).mono_set
      (by rw [Set.uIcc_of_le hab]
          exact Set.uIcc_subset_Icc (hsub_icc ht₁) (hsub_icc ht₂))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii t₁ ht₁) hii_12]
  ring

private lemma exists_weak_parabolic_solution_shifted {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (h_dense : DenseRange ι)
    (Ltilde : V →L[ℝ] (V →L[ℝ] ℝ)) {c0 : ℝ} (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(Ltilde v v) ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a < b)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)}
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Set.Icc a b)))
    (hB_norm : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2)
    (h : H) :
    ∃ (uH : ℝ → H) (u : ℝ → V) (u' : ℝ → (V →L[ℝ] ℝ)),
      IsWeakParabolicEnergySolution ι Ltilde B (fun _ => 0) a b uH u u' ∧ uH a = h := by
  obtain ⟨u₀, hu_meas, hu_sq, hvar⟩ :=
    lions_weak_L2_solution ι Ltilde hc0 hcoerc hab hB_meas hB_norm h
  let u' : ℝ → (V →L[ℝ] ℝ) := fun s => Ltilde (u₀ s) + B s (u₀ s)
  have hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)) := by
    have h1 : AEStronglyMeasurable (fun s => Ltilde (u₀ s)) (volume.restrict (Set.Icc a b)) :=
      Ltilde.continuous.comp_aestronglyMeasurable hu_meas
    have h2 : AEStronglyMeasurable (fun s => B s (u₀ s)) (volume.restrict (Set.Icc a b)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hB_meas.prodMk hu_meas)
    exact h1.add h2
  have hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b) := by
    refine (hu_sq.const_mul ((‖Ltilde‖ + c0 / 2) ^ 2)).mono'
      (hu'_meas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hB_le : ‖B s (u₀ s)‖ ≤ (c0 / 2) * ‖u₀ s‖ :=
      ((B s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB_norm s hs) (norm_nonneg _))
    have hnorm : ‖u' s‖ ≤ (‖Ltilde‖ + c0 / 2) * ‖u₀ s‖ := by
      calc ‖Ltilde (u₀ s) + B s (u₀ s)‖ ≤ ‖Ltilde (u₀ s)‖ + ‖B s (u₀ s)‖ := norm_add_le _ _
        _ ≤ ‖Ltilde‖ * ‖u₀ s‖ + (c0 / 2) * ‖u₀ s‖ := add_le_add (Ltilde.le_opNorm _) hB_le
        _ = (‖Ltilde‖ + c0 / 2) * ‖u₀ s‖ := by ring
    have hnn : 0 ≤ (‖Ltilde‖ + c0 / 2) * ‖u₀ s‖ := by positivity
    calc ‖u' s‖ ^ 2 ≤ ((‖Ltilde‖ + c0 / 2) * ‖u₀ s‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (u' s), hnn]) hnorm
      _ = (‖Ltilde‖ + c0 / 2) ^ 2 * ‖u₀ s‖ ^ 2 := by ring
  let ε₀ : ℝ := (b - a) / 4
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hab' : a < b - ε₀ := by dsimp [ε₀]; linarith
  obtain ⟨uL, huL_cont, huL_ae, huL_weak⟩ :=
    continuous_rep_on_left_subinterval ι hε₀ hab' (fun v => inner ℝ h (ι v))
      hu_meas hu_sq hu'_meas hu'_sq (fun v => by
        filter_upwards [hvar v] with s hs
        simpa [u'] using hs)
  -- Time reversal `rev s = a + b - s` for `[a + ε₀, b]`
  let rev : ℝ → ℝ := fun s => a + b - s
  have hrev_mp : MeasurePreserving rev (volume.restrict (Set.Icc a b))
      (volume.restrict (Set.Icc a b)) := by
    have h1 := Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)
    have hpre : rev ⁻¹' Set.Icc a b = Set.Icc a b := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Icc, rev]
      constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hemb : MeasurableEmbedding rev := (Homeomorph.subLeft (a + b)).measurableEmbedding
    have h2 := h1.restrict_preimage_emb hemb (Set.Icc a b)
    rwa [hpre] at h2
  let u₀R : ℝ → V := fun s => u₀ (rev s)
  let u'R : ℝ → (V →L[ℝ] ℝ) := fun s => -(u' (rev s))
  let cR : V → ℝ := fun v => inner ℝ h (ι v) + ∫ τ in a..b, u' τ v
  have hu₀R_meas : AEStronglyMeasurable u₀R (volume.restrict (Set.Icc a b)) :=
    hu_meas.comp_quasiMeasurePreserving hrev_mp.quasiMeasurePreserving
  have hu₀R_sq : IntegrableOn (fun s => ‖u₀R s‖ ^ 2) (Set.Icc a b) :=
    hrev_mp.integrable_comp_of_integrable hu_sq
  have hu'R_meas : AEStronglyMeasurable u'R (volume.restrict (Set.Icc a b)) :=
    (hu'_meas.comp_quasiMeasurePreserving hrev_mp.quasiMeasurePreserving).neg
  have hu'R_sq : IntegrableOn (fun s => ‖u'R s‖ ^ 2) (Set.Icc a b) := by
    have hpos : IntegrableOn (fun s => ‖u' (rev s)‖ ^ 2) (Set.Icc a b) :=
      hrev_mp.integrable_comp_of_integrable hu'_sq
    simpa [u'R, norm_neg] using hpos
  have hu'_int : IntegrableOn u' (Set.Icc a b) := integrableOn_of_sq_integrable hu'_meas hu'_sq
  have hvarR : ∀ v : V, ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      inner ℝ (ι (u₀R s)) (ι v) = cR v + ∫ τ in a..s, u'R τ v := by
    intro v
    have hvar_rev := hrev_mp.quasiMeasurePreserving.tendsto_ae.eventually (hvar v)
    filter_upwards [hvar_rev, ae_restrict_mem measurableSet_Icc] with s hs_var hs_icc
    let evV : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hgv_int : IntegrableOn (fun τ => u' τ v) (Set.Icc a b) := evV.integrable_comp hu'_int
    have hgv_ii : IntervalIntegrable (fun τ => u' τ v) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hgv_int
    have hsub_1 : IntervalIntegrable (fun τ => u' τ v) volume a (rev s) :=
      hgv_ii.mono_set (by
        rw [Set.uIcc_of_le hab.le]
        exact Set.uIcc_subset_Icc (left_mem_Icc.mpr hab.le)
          ⟨by dsimp [rev]; linarith [hs_icc.2], by dsimp [rev]; linarith [hs_icc.1]⟩)
    have hsub_2 : IntervalIntegrable (fun τ => u' τ v) volume (rev s) b :=
      hgv_ii.mono_set (by
        rw [Set.uIcc_of_le hab.le]
        exact Set.uIcc_subset_Icc
          ⟨by dsimp [rev]; linarith [hs_icc.2], by dsimp [rev]; linarith [hs_icc.1]⟩
          (right_mem_Icc.mpr hab.le))
    have hadj := intervalIntegral.integral_add_adjacent_intervals hsub_1 hsub_2
    have hcomp : ∫ τ in a..s, u'R τ v = -(∫ τ in (rev s)..b, u' τ v) := by
      change ∫ τ in a..s, -(u' (a + b - τ) v) = -(∫ τ in (rev s)..b, u' τ v)
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left (fun x => u' x v) (a + b),
        show a + b - s = rev s from rfl, show a + b - a = b by ring]
    dsimp [u₀R, cR]
    rw [hs_var, hcomp]
    dsimp [u'] at hadj ⊢
    linarith
  obtain ⟨uR_rev, huR_rev_cont, huR_rev_ae, huR_rev_weak⟩ :=
    continuous_rep_on_left_subinterval ι hε₀ hab' cR
      hu₀R_meas hu₀R_sq hu'R_meas hu'R_sq hvarR
  let uR : ℝ → H := fun t => uR_rev (rev t)
  have hrev_map_R : Set.MapsTo rev (Set.Icc (a + ε₀) b) (Set.Icc a (b - ε₀)) := by
    intro t ht
    exact ⟨by dsimp [rev]; linarith [ht.2], by dsimp [rev]; linarith [ht.1]⟩
  have huR_cont : ContinuousOn uR (Set.Icc (a + ε₀) b) :=
    huR_rev_cont.comp (continuous_const.sub continuous_id).continuousOn hrev_map_R
  have hrev_mp_R : MeasurePreserving rev (volume.restrict (Set.Icc (a + ε₀) b))
      (volume.restrict (Set.Icc a (b - ε₀))) := by
    have h1 := Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)
    have hpre : rev ⁻¹' Set.Icc a (b - ε₀) = Set.Icc (a + ε₀) b := by
      ext t
      simp only [Set.mem_preimage, Set.mem_Icc, rev]
      constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hemb : MeasurableEmbedding rev := (Homeomorph.subLeft (a + b)).measurableEmbedding
    have h2 := h1.restrict_preimage_emb hemb (Set.Icc a (b - ε₀))
    rwa [hpre] at h2
  have huR_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (a + ε₀) b)), uR t = ι (u₀ t) := by
    have hae := hrev_mp_R.quasiMeasurePreserving.tendsto_ae.eventually huR_rev_ae
    filter_upwards [hae] with t ht
    have hrev_idem : rev (rev t) = t := by dsimp [rev]; ring
    simpa [uR, u₀R, hrev_idem] using ht
  have huR_weak : ∀ (v : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc (a + ε₀) b → t₂ ∈ Set.Icc (a + ε₀) b →
      inner ℝ (uR t₂) (ι v) - inner ℝ (uR t₁) (ι v) = ∫ s in t₁..t₂, u' s v := by
    intro v t₁ t₂ ht₁ ht₂
    have hw := huR_rev_weak v (rev t₁) (rev t₂) (hrev_map_R ht₁) (hrev_map_R ht₂)
    change inner ℝ (uR t₂) (ι v) - inner ℝ (uR t₁) (ι v) =
      ∫ s in (a + b - t₁)..(a + b - t₂), -(u' (a + b - s)) v at hw
    rw [hw, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun x => u' x v) (a + b)]
    have h1 : a + b - (a + b - t₂) = t₂ := by ring
    have h2 : a + b - (a + b - t₁) = t₁ := by ring
    rw [h1, h2, intervalIntegral.integral_symm t₁ t₂]
    ring
  -- Glue `uL` on `[a, b - ε₀]` and `uR` on `[a + ε₀, b]`
  have hmid_lt : a + ε₀ < b - ε₀ := by dsimp [ε₀]; linarith
  have hLR_eq : ∀ t ∈ Set.Icc (a + ε₀) (b - ε₀), uL t = uR t := by
    have hsubL : Set.Icc (a + ε₀) (b - ε₀) ⊆ Set.Icc a (b - ε₀) :=
      fun t ht => ⟨by linarith [ht.1], ht.2⟩
    have hsubR : Set.Icc (a + ε₀) (b - ε₀) ⊆ Set.Icc (a + ε₀) b :=
      fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    have hcont_diff : ContinuousOn (fun t => uL t - uR t) (Set.Icc (a + ε₀) (b - ε₀)) :=
      (huL_cont.mono hsubL).sub (huR_cont.mono hsubR)
    let F_diff : C(Set.Icc (a + ε₀) (b - ε₀), H) :=
      ⟨fun t => uL t.1 - uR t.1, continuousOn_iff_continuous_domRestrict.mp hcont_diff⟩
    have haeL := huL_ae.filter_mono (ae_mono (Measure.restrict_mono hsubL le_rfl))
    have haeR := huR_ae.filter_mono (ae_mono (Measure.restrict_mono hsubR le_rfl))
    have hF0 : F_diff = 0 := by
      refine continuousOn_Icc_eq_zero_of_ae hmid_lt ?_
      filter_upwards [haeL, haeR, ae_restrict_mem measurableSet_Icc] with t h1 h2 _
      dsimp [weakTestEvalExt]
      split_ifs
      change uL t - uR t = 0
      rw [h1, h2, sub_self]
    intro t ht
    have h0 := congrArg (fun f : C(Set.Icc (a + ε₀) (b - ε₀), H) => f ⟨t, ht⟩) hF0
    change uL t - uR t = 0 at h0
    exact sub_eq_zero.mp h0
  let uH : ℝ → H := fun t => if t ≤ b - ε₀ then uL t else uR t
  have huH_L : ∀ t ∈ Set.Icc a (b - ε₀), uH t = uL t := fun t ht => by
    dsimp [uH]
    split_ifs with hle
    · rfl
    · exact absurd ht.2 hle
  have huH_R : ∀ t ∈ Set.Icc (a + ε₀) b, uH t = uR t := fun t ht => by
    dsimp [uH]
    split_ifs with hle
    · exact hLR_eq t ⟨ht.1, hle⟩
    · rfl
  have huH_cont : ContinuousOn uH (Set.Icc a b) := by
    have hcov : Set.Icc a b = Set.Icc a (b - ε₀) ∪ Set.Icc (a + ε₀) b := by
      ext t
      simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hle : t ≤ b - ε₀
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨by linarith, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith, h2⟩
    rw [hcov]
    have hCL : ContinuousOn uH (Set.Icc a (b - ε₀)) :=
      huL_cont.congr (fun t ht => huH_L t ht)
    have hCR : ContinuousOn uH (Set.Icc (a + ε₀) b) :=
      huR_cont.congr (fun t ht => huH_R t ht)
    exact hCL.union_of_isClosed hCR isClosed_Icc isClosed_Icc
  have huH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), uH s = ι (u₀ s) := by
    have hL_null : volume ({s | uL s ≠ ι (u₀ s)} ∩ Set.Icc a (b - ε₀)) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Icc]
      exact ae_iff.mp huL_ae
    have hR_null : volume ({s | uR s ≠ ι (u₀ s)} ∩ Set.Icc (a + ε₀) b) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Icc]
      exact ae_iff.mp huR_ae
    rw [ae_iff]
    have hsub : {s | ¬ uH s = ι (u₀ s)} ∩ Set.Icc a b ⊆
        ({s | uL s ≠ ι (u₀ s)} ∩ Set.Icc a (b - ε₀)) ∪
          ({s | uR s ≠ ι (u₀ s)} ∩ Set.Icc (a + ε₀) b) := by
      intro s ⟨hne, hsab⟩
      by_cases hle : s ≤ b - ε₀
      · left
        refine ⟨?_, hsab.1, hle⟩
        change uH s ≠ ι (u₀ s) at hne
        change uL s ≠ ι (u₀ s)
        rwa [← huH_L s ⟨hsab.1, hle⟩]
      · right
        have hsR : s ∈ Set.Icc (a + ε₀) b := ⟨by linarith, hsab.2⟩
        refine ⟨?_, hsR⟩
        change uH s ≠ ι (u₀ s) at hne
        change uR s ≠ ι (u₀ s)
        rwa [← huH_R s hsR]
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null hsub (measure_union_null hL_null hR_null)
  have huH_weak : ∀ (v : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (uH t₂) (ι v) - inner ℝ (uH t₁) (ι v) = ∫ s in t₁..t₂, u' s v := by
    intro v t₁ t₂ ht₁ ht₂
    let m : ℝ := (a + b) / 2
    have hm_L : m ∈ Set.Icc a (b - ε₀) := ⟨by dsimp [m]; linarith, by dsimp [m, ε₀]; linarith⟩
    have hm_R : m ∈ Set.Icc (a + ε₀) b := ⟨by dsimp [m, ε₀]; linarith, by dsimp [m]; linarith⟩
    have hstep : ∀ t ∈ Set.Icc a b,
        inner ℝ (uH t) (ι v) - inner ℝ (uH m) (ι v) = ∫ s in m..t, u' s v := by
      intro t ht
      by_cases hle : t ≤ b - ε₀
      · rw [huH_L t ⟨ht.1, hle⟩, huH_L m hm_L]
        exact huL_weak v m t hm_L ⟨ht.1, hle⟩
      · have htR : t ∈ Set.Icc (a + ε₀) b := ⟨by linarith, ht.2⟩
        rw [huH_R t htR, huH_R m hm_R]
        exact huR_weak v m t hm_R htR
    have h1 := hstep t₁ ht₁
    have h2 := hstep t₂ ht₂
    let evV : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hgv_ii : IntervalIntegrable (fun s => u' s v) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr (evV.integrable_comp hu'_int)
    have hm_ab : m ∈ Set.Icc a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hii_t1_m : IntervalIntegrable (fun s => u' s v) volume t₁ m :=
      hgv_ii.mono_set (by rw [Set.uIcc_of_le hab.le]; exact Set.uIcc_subset_Icc ht₁ hm_ab)
    have hii_m_t2 : IntervalIntegrable (fun s => u' s v) volume m t₂ :=
      hgv_ii.mono_set (by rw [Set.uIcc_of_le hab.le]; exact Set.uIcc_subset_Icc hm_ab ht₂)
    have hadj := intervalIntegral.integral_add_adjacent_intervals hii_t1_m hii_m_t2
    rw [intervalIntegral.integral_symm t₁ m] at h1
    linarith
  have huH_init : uH a = h := by
    have h_inner_a : ∀ v : V, inner ℝ (uH a) (ι v) = inner ℝ h (ι v) := by
      intro v
      have haL : a ∈ Set.Icc a (b - ε₀) := left_mem_Icc.mpr hab'.le
      have hsubL : Set.Icc a (b - ε₀) ⊆ Set.Icc a b :=
        fun s hs => ⟨hs.1, by linarith [hs.2]⟩
      have hvar_sub := (hvar v).filter_mono (ae_mono (Measure.restrict_mono hsubL le_rfl))
      have hcont_lhs : ContinuousOn (fun s => inner ℝ (uL s) (ι v)) (Set.Icc a (b - ε₀)) :=
        huL_cont.inner continuousOn_const
      let evV : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
      have hgv_int : IntegrableOn (fun τ => u' τ v) (Set.Icc a b) :=
        evV.integrable_comp hu'_int
      have hcont_rhs : ContinuousOn (fun s => inner ℝ h (ι v) + ∫ τ in a..s, u' τ v)
          (Set.Icc a (b - ε₀)) := by
        have huicc : IntegrableOn (fun τ => u' τ v) (Set.uIcc a b) volume := by
          rwa [Set.uIcc_of_le hab.le]
        have hc := intervalIntegral.continuousOn_primitive_interval huicc
        rw [Set.uIcc_of_le hab.le] at hc
        exact continuousOn_const.add (hc.mono hsubL)
      let F_init : C(Set.Icc a (b - ε₀), ℝ) :=
        ⟨fun s => inner ℝ (uL s.1) (ι v) - (inner ℝ h (ι v) + ∫ τ in a..s.1, u' τ v),
          continuousOn_iff_continuous_domRestrict.mp (hcont_lhs.sub hcont_rhs)⟩
      have hF0 : F_init = 0 := by
        refine continuousOn_Icc_eq_zero_of_ae hab' ?_
        filter_upwards [huL_ae, hvar_sub, ae_restrict_mem measurableSet_Icc] with s h1 h2 _
        dsimp [weakTestEvalExt]
        split_ifs
        change inner ℝ (uL s) (ι v) - (inner ℝ h (ι v) + ∫ τ in a..s, u' τ v) = 0
        rw [h1]
        simpa [u'] using sub_eq_zero.mpr h2
      have h0 := congrArg (fun f : C(Set.Icc a (b - ε₀), ℝ) => f ⟨a, haL⟩) hF0
      change inner ℝ (uL a) (ι v) - (inner ℝ h (ι v) + ∫ τ in a..a, u' τ v) = 0 at h0
      rw [intervalIntegral.integral_same, add_zero] at h0
      rw [huH_L a haL]
      linarith
    have hinner_diff : ∀ v : V, inner ℝ (uH a - h) (ι v) = 0 := fun v => by
      rw [inner_sub_left, h_inner_a v, sub_self]
    have hfn_zero : (fun x : H => inner ℝ (uH a - h) x) = fun _ => 0 :=
      h_dense.equalizer (innerSL ℝ (uH a - h)).continuous continuous_const
        (funext fun v => hinner_diff v)
    have hnorm0 : ‖uH a - h‖ ^ 2 = 0 := by
      have h0 := congrFun hfn_zero (uH a - h)
      simpa [real_inner_self_eq_norm_sq] using h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  refine ⟨uH, u₀, u', ?_, huH_init⟩
  refine ⟨huH_cont, hu_meas, hu_sq, huH_ae, hu'_meas, hu'_sq, huH_weak, ?_⟩
  exact ae_of_all _ fun s => by simp [u']

private lemma exists_weak_parabolic_solution {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (h_dense : DenseRange ι)
    (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (_hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a < b)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)}
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Set.Icc a b)))
    (hB_norm : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2)
    (h : H) :
    ∃ (uH : ℝ → H) (u : ℝ → V) (u' : ℝ → (V →L[ℝ] ℝ)),
      IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b uH u u' ∧ uH a = h := by
  let Ltilde : V →L[ℝ] (V →L[ℝ] ℝ) := L - C0 • hilbertDualCLM ι
  have hcoerc_tilde : ∀ v : V, -(Ltilde v v) ≥ c0 * ‖v‖ ^ 2 := fun v => by
    have hlt : Ltilde v v = L v v - C0 * ‖ι v‖ ^ 2 := by
      dsimp [Ltilde]
      simp [hilbertDualCLM_apply]
    linarith [hcoerc v]
  obtain ⟨wH, w, w', hw_sol, hw_init⟩ :=
    exists_weak_parabolic_solution_shifted ι h_dense Ltilde hc0 hcoerc_tilde hab hB_meas hB_norm h
  rcases hw_sol with ⟨hwH_cont, hw_meas, hw_sq, hwH_ae, hw'_meas, hw'_sq, hw_weak, hw'_eq⟩
  let e : ℝ → ℝ := fun t => Real.exp (C0 * (t - a))
  have he_cont : Continuous e := by dsimp [e]; fun_prop
  obtain ⟨Ce, hCe⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    he_cont.continuousOn
  let uH : ℝ → H := fun t => e t • wH t
  let u : ℝ → V := fun t => e t • w t
  let u' : ℝ → (V →L[ℝ] ℝ) := fun s => L (u s) + B s (u s)
  have huH_cont : ContinuousOn uH (Set.Icc a b) := he_cont.continuousOn.smul hwH_cont
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)) :=
    (he_cont.continuousOn.aestronglyMeasurable measurableSet_Icc).smul hw_meas
  have hu_sq : IntegrableOn (fun s => ‖u s‖ ^ 2) (Set.Icc a b) := by
    refine (hw_sq.const_mul (Ce ^ 2)).mono' (hu_meas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [u]
    rw [norm_smul, mul_pow]
    have hCe_s : ‖e s‖ ≤ Ce := hCe s hs
    have hsq : ‖e s‖ ^ 2 ≤ Ce ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (e s), hCe_s]) hCe_s
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have huH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), uH s = ι (u s) := by
    filter_upwards [hwH_ae] with s hs
    simp [uH, u, hs, map_smul]
  have hu'_meas : AEStronglyMeasurable u' (volume.restrict (Set.Icc a b)) :=
    (L.continuous.comp_aestronglyMeasurable hu_meas).add
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hB_meas.prodMk hu_meas))
  have hu'_sq : IntegrableOn (fun s => ‖u' s‖ ^ 2) (Set.Icc a b) := by
    refine (hu_sq.const_mul ((‖L‖ + c0 / 2) ^ 2)).mono' (hu'_meas.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hB_le : ‖B s (u s)‖ ≤ (c0 / 2) * ‖u s‖ :=
      ((B s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hB_norm s hs) (norm_nonneg _))
    have hnorm : ‖u' s‖ ≤ (‖L‖ + c0 / 2) * ‖u s‖ := by
      calc ‖L (u s) + B s (u s)‖ ≤ ‖L (u s)‖ + ‖B s (u s)‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖u s‖ + (c0 / 2) * ‖u s‖ := add_le_add (L.le_opNorm _) hB_le
        _ = (‖L‖ + c0 / 2) * ‖u s‖ := by ring
    have hnn : 0 ≤ (‖L‖ + c0 / 2) * ‖u s‖ := by positivity
    calc ‖u' s‖ ^ 2 ≤ ((‖L‖ + c0 / 2) * ‖u s‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (u' s), hnn]) hnorm
      _ = (‖L‖ + c0 / 2) ^ 2 * ‖u s‖ ^ 2 := by ring
  have hu_weak : ∀ (v : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (uH t₂) (ι v) - inner ℝ (uH t₁) (ι v) = ∫ s in t₁..t₂, u' s v := by
    intro v t₁ t₂ ht₁ ht₂
    let vH : ℝ → H := fun t => e t • ι v
    let v_fun : ℝ → V := fun t => e t • v
    let v' : ℝ → (V →L[ℝ] ℝ) := fun t => (C0 * e t) • hilbertDualCLM ι v
    have hvH_cont : ContinuousOn vH (Set.Icc a b) :=
      (he_cont.smul continuous_const).continuousOn
    have hv_meas : AEStronglyMeasurable v_fun (volume.restrict (Set.Icc a b)) :=
      (he_cont.smul continuous_const).continuousOn.aestronglyMeasurable measurableSet_Icc
    have hv_sq : IntegrableOn (fun s => ‖v_fun s‖ ^ 2) (Set.Icc a b) :=
      ((he_cont.smul continuous_const).norm.pow 2).continuousOn.integrableOn_Icc
    have hvH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), vH s = ι (v_fun s) :=
      ae_of_all _ fun s => by simp [vH, v_fun, map_smul]
    have hv'_cont : Continuous v' := ((continuous_const.mul he_cont).smul continuous_const)
    have hv'_meas : AEStronglyMeasurable v' (volume.restrict (Set.Icc a b)) :=
      hv'_cont.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hv'_sq : IntegrableOn (fun s => ‖v' s‖ ^ 2) (Set.Icc a b) :=
      (hv'_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have hv_weak : ∀ (x : V) (s₁ s₂ : ℝ), s₁ ∈ Set.Icc a b → s₂ ∈ Set.Icc a b →
        inner ℝ (vH s₂) (ι x) - inner ℝ (vH s₁) (ι x) = ∫ s in s₁..s₂, v' s x := by
      intro x s₁ s₂ _ _
      have hderiv : ∀ s ∈ Set.uIcc s₁ s₂,
          HasDerivAt (fun r => e r * inner ℝ (ι v) (ι x))
            (C0 * e s * inner ℝ (ι v) (ι x)) s := by
        intro s _
        have hd : HasDerivAt e (C0 * e s) s := by
          have h1 : HasDerivAt (fun r => C0 * (r - a)) C0 s := by
            simpa using ((hasDerivAt_id s).sub_const a).const_mul C0
          simpa [e, mul_comm] using h1.exp
        exact hd.mul_const _
      have hint_e : IntervalIntegrable (fun s => C0 * e s * inner ℝ (ι v) (ι x)) volume s₁ s₂ :=
        ((continuous_const.mul he_cont).mul continuous_const).intervalIntegrable s₁ s₂
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_e
      calc inner ℝ (vH s₂) (ι x) - inner ℝ (vH s₁) (ι x)
          = e s₂ * inner ℝ (ι v) (ι x) - e s₁ * inner ℝ (ι v) (ι x) := by
            simp [vH, inner_smul_left]
        _ = ∫ s in s₁..s₂, C0 * e s * inner ℝ (ι v) (ι x) := hftc.symm
        _ = ∫ s in s₁..s₂, v' s x := by
            refine intervalIntegral.integral_congr fun s _ => ?_
            simp [v', hilbertDualCLM_apply]
    have hprod := weak_product_rule ι hab.le hwH_cont hw_meas hw_sq hwH_ae hw'_meas hw'_sq
      hw_weak hvH_cont hv_meas hv_sq hvH_ae hv'_meas hv'_sq hv_weak ht₁ ht₂
    have hLHS : inner ℝ (uH t₂) (ι v) - inner ℝ (uH t₁) (ι v) =
        inner ℝ (wH t₂) (vH t₂) - inner ℝ (wH t₁) (vH t₁) := by
      simp only [uH, vH, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    rw [hLHS, hprod]
    have hae_rhs : (fun s => w' s (v_fun s) + v' s (w s)) =ᵐ[
        volume.restrict (Set.uIoc t₁ t₂)] (fun s => u' s v) := by
      have huoc_sub : Set.uIoc t₁ t₂ ⊆ Set.Icc a b :=
        Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ht₁ ht₂)
      filter_upwards [hw'_eq.filter_mono (ae_mono (Measure.restrict_mono huoc_sub le_rfl))] with
        s hs_eq
      rw [hs_eq]
      simp only [v_fun, v', u', u, Ltilde, hilbertDualCLM_apply, add_apply,
        sub_apply, smul_apply, add_zero, map_smul, smul_eq_mul,
        real_inner_comm (ι v) (ι (w s))]
      ring
    exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae_rhs)
  refine ⟨uH, u, u', ⟨huH_cont, hu_meas, hu_sq, huH_ae, hu'_meas, hu'_sq, hu_weak, ?_⟩, ?_⟩
  · exact ae_of_all _ fun s => by simp [u']
  · simp [uH, e, hw_init]

/-! ### Section 5: Linear evolution operators and main Section 13 theorem -/

private lemma integrableOn_sq_linear_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {g₁ g₂ : ℝ → E} (c₁ c₂ : ℝ)
    (hm₁ : AEStronglyMeasurable g₁ (volume.restrict s))
    (hs₁ : IntegrableOn (fun t => ‖g₁ t‖ ^ 2) s)
    (hm₂ : AEStronglyMeasurable g₂ (volume.restrict s))
    (hs₂ : IntegrableOn (fun t => ‖g₂ t‖ ^ 2) s) :
    IntegrableOn (fun t => ‖c₁ • g₁ t + c₂ • g₂ t‖ ^ 2) s := by
  refine ((hs₁.const_mul (2 * c₁ ^ 2)).add (hs₂.const_mul (2 * c₂ ^ 2))).mono'
    (((hm₁.const_smul c₁).add (hm₂.const_smul c₂)).norm.pow 2) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htr := norm_add_le (c₁ • g₁ t) (c₂ • g₂ t)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htr
  have hnn : 0 ≤ |c₁| * ‖g₁ t‖ + |c₂| * ‖g₂ t‖ := by positivity
  have hsq : ‖c₁ • g₁ t + c₂ • g₂ t‖ ^ 2 ≤ (|c₁| * ‖g₁ t‖ + |c₂| * ‖g₂ t‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (c₁ • g₁ t + c₂ • g₂ t), hnn]) htr
  calc ‖c₁ • g₁ t + c₂ • g₂ t‖ ^ 2 ≤ (|c₁| * ‖g₁ t‖ + |c₂| * ‖g₂ t‖) ^ 2 := hsq
    _ ≤ 2 * (|c₁| * ‖g₁ t‖) ^ 2 + 2 * (|c₂| * ‖g₂ t‖) ^ 2 := by
        nlinarith [sq_nonneg (|c₁| * ‖g₁ t‖ - |c₂| * ‖g₂ t‖)]
    _ = 2 * c₁ ^ 2 * ‖g₁ t‖ ^ 2 + 2 * c₂ ^ 2 * ‖g₂ t‖ ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
        ring

private lemma weak_solution_linear_comb {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (L : V →L[ℝ] (V →L[ℝ] ℝ)) {a b : ℝ} (hab : a ≤ b)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)}
    {u₁H u₂H : ℝ → H} {u₁ u₂ : ℝ → V} {u₁' u₂' : ℝ → (V →L[ℝ] ℝ)}
    (c₁ c₂ : ℝ)
    (hsol₁ : IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b u₁H u₁ u₁')
    (hsol₂ : IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b u₂H u₂ u₂') :
    IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b
      (fun t => c₁ • u₁H t + c₂ • u₂H t)
      (fun t => c₁ • u₁ t + c₂ • u₂ t)
      (fun s => c₁ • u₁' s + c₂ • u₂' s) := by
  rcases hsol₁ with ⟨h1C, h1m, h1sq, h1ae, h1'm, h1'sq, h1w, h1'e⟩
  rcases hsol₂ with ⟨h2C, h2m, h2sq, h2ae, h2'm, h2'sq, h2w, h2'e⟩
  refine ⟨(h1C.const_smul c₁).add (h2C.const_smul c₂),
    (h1m.const_smul c₁).add (h2m.const_smul c₂),
    integrableOn_sq_linear_comb c₁ c₂ h1m h1sq h2m h2sq, ?_,
    (h1'm.const_smul c₁).add (h2'm.const_smul c₂),
    integrableOn_sq_linear_comb c₁ c₂ h1'm h1'sq h2'm h2'sq, ?_, ?_⟩
  · filter_upwards [h1ae, h2ae] with s hs1 hs2
    simp [hs1, hs2, map_add, map_smul]
  · intro x t₁ t₂ ht₁ ht₂
    have h1 := h1w x t₁ t₂ ht₁ ht₂
    have h2 := h2w x t₁ t₂ ht₁ ht₂
    let evX : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
    have hi1 : IntervalIntegrable (fun s => u₁' s x) volume t₁ t₂ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (evX.integrable_comp (integrableOn_of_sq_integrable h1'm h1'sq))).mono_set
          (by rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc ht₁ ht₂)
    have hi2 : IntervalIntegrable (fun s => u₂' s x) volume t₁ t₂ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (evX.integrable_comp (integrableOn_of_sq_integrable h2'm h2'sq))).mono_set
          (by rw [Set.uIcc_of_le hab]; exact Set.uIcc_subset_Icc ht₁ ht₂)
    have hadd := intervalIntegral.integral_add (hi1.const_mul c₁) (hi2.const_mul c₂)
    simp only [intervalIntegral.integral_const_mul] at hadd
    simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    have hlhs : (c₁ * inner ℝ (u₁H t₂) (ι x) + c₂ * inner ℝ (u₂H t₂) (ι x)) -
        (c₁ * inner ℝ (u₁H t₁) (ι x) + c₂ * inner ℝ (u₂H t₁) (ι x)) =
        c₁ * (inner ℝ (u₁H t₂) (ι x) - inner ℝ (u₁H t₁) (ι x)) +
        c₂ * (inner ℝ (u₂H t₂) (ι x) - inner ℝ (u₂H t₁) (ι x)) := by ring
    rw [hlhs, h1, h2, ← hadd]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp
  · filter_upwards [h1'e, h2'e] with s hs1 hs2
    rw [hs1, hs2]
    ext v
    simp [map_add, map_smul]
    ring

private lemma weak_solution_unique {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 2)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)}
    (hB : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2)
    {u₁H u₂H : ℝ → H} {u₁ u₂ : ℝ → V} {u₁' u₂' : ℝ → (V →L[ℝ] ℝ)}
    (hsol₁ : IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b u₁H u₁ u₁')
    (hsol₂ : IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b u₂H u₂ u₂')
    (hinit : u₁H a = u₂H a) :
    ∀ t ∈ Set.Icc a b, u₁H t = u₂H t := by
  have hw := weak_solution_linear_comb ι L hab 1 (-1) hsol₁ hsol₂
  have hf : IntegrableOn (fun _ : ℝ => ‖(0 : V →L[ℝ] ℝ)‖ ^ 2) (Set.Icc a b) := by simp
  have ⟨hsup, _⟩ := weak_energy_part1 ι L hC0 hc0 hcoerc hab hlen hB hf hw
  have ha0 : (1 : ℝ) • u₁H a + (-1 : ℝ) • u₂H a = 0 := by simp [hinit]
  have hf0 : Real.sqrt (∫ _ in Set.Icc a b, ‖(0 : V →L[ℝ] ℝ)‖ ^ 2) = 0 := by simp
  intro t ht
  have ht0 := hsup t ht
  rw [ha0, norm_zero, hf0, add_zero, mul_zero, norm_le_zero_iff] at ht0
  have ht' : u₁H t - u₂H t = 0 := by simpa [one_smul, neg_smul, sub_eq_add_neg] using ht0
  exact sub_eq_zero.mp ht'

private lemma homogeneous_evolution_clm {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (h_dense : DenseRange ι)
    (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 2)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)}
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Set.Icc a b)))
    (hB_norm : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2) :
    let K : ℝ := max (Real.exp (4 * C0)) ((2 / c0) * Real.exp (4 * C0))
    let C₁ : ℝ := max (Real.sqrt (K * max 1 (2 / c0))) ((2 / c0) * Real.exp (4 * C0))
    ∃ U : H →L[ℝ] H, ‖U‖ ≤ C₁ ∧
      ∀ h : H, ∃ (uH : ℝ → H) (u : ℝ → V) (u' : ℝ → (V →L[ℝ] ℝ)),
        IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b uH u u' ∧
          uH a = h ∧ uH b = U h := by
  intro K C₁
  have hex : ∀ h : H, ∃ (uH : ℝ → H) (u : ℝ → V) (u' : ℝ → (V →L[ℝ] ℝ)),
      IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b uH u u' ∧ uH a = h :=
    fun h => exists_weak_parabolic_solution ι h_dense L hC0 hc0 hcoerc hab hB_meas hB_norm h
  let uH_c : H → ℝ → H := fun h => Classical.choose (hex h)
  let u_c : H → ℝ → V := fun h => Classical.choose (Classical.choose_spec (hex h))
  let u'_c : H → ℝ → (V →L[ℝ] ℝ) :=
    fun h => Classical.choose (Classical.choose_spec (Classical.choose_spec (hex h)))
  have hspec : ∀ h : H,
      IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b (uH_c h) (u_c h) (u'_c h) ∧
        uH_c h a = h :=
    fun h => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hex h)))
  let U_lm : H →ₗ[ℝ] H :=
    { toFun := fun h => uH_c h b
      map_add' := fun h₁ h₂ => by
        have hcomb := weak_solution_linear_comb ι L hab.le 1 1 (hspec h₁).1 (hspec h₂).1
        have hinit : (1 : ℝ) • uH_c h₁ a + (1 : ℝ) • uH_c h₂ a = uH_c (h₁ + h₂) a := by
          simp [(hspec h₁).2, (hspec h₂).2, (hspec (h₁ + h₂)).2]
        have hu := weak_solution_unique ι L hC0 hc0 hcoerc hab.le hlen hB_norm
          (hspec (h₁ + h₂)).1 hcomb hinit.symm b (right_mem_Icc.mpr hab.le)
        simpa using hu
      map_smul' := fun r h => by
        have hcomb := weak_solution_linear_comb ι L hab.le r 0 (hspec h).1 (hspec h).1
        have hinit : r • uH_c h a + (0 : ℝ) • uH_c h a = uH_c (r • h) a := by
          simp [(hspec h).2, (hspec (r • h)).2]
        have hu := weak_solution_unique ι L hC0 hc0 hcoerc hab.le hlen hB_norm
          (hspec (r • h)).1 hcomb hinit.symm b (right_mem_Icc.mpr hab.le)
        simpa using hu }
  have hC₁_nn : 0 ≤ C₁ :=
    le_trans (mul_pos (by positivity) (Real.exp_pos _)).le (le_max_right _ _)
  have hf0 : IntegrableOn (fun _ : ℝ => ‖(0 : V →L[ℝ] ℝ)‖ ^ 2) (Set.Icc a b) := by simp
  have hbound : ∀ h : H, ‖U_lm h‖ ≤ C₁ * ‖h‖ := fun h => by
    have ⟨hsup, _⟩ := weak_energy_part1 ι L hC0 hc0 hcoerc hab.le hlen hB_norm hf0 (hspec h).1
    have hb := hsup b (right_mem_Icc.mpr hab.le)
    have hf0_sq : Real.sqrt (∫ _ in Set.Icc a b, ‖(0 : V →L[ℝ] ℝ)‖ ^ 2) = 0 := by simp
    change ‖uH_c h b‖ ≤ C₁ * ‖h‖
    rw [(hspec h).2, hf0_sq, add_zero] at hb
    exact hb
  refine ⟨U_lm.mkContinuous C₁ hbound, LinearMap.mkContinuous_norm_le U_lm hC₁_nn hbound,
    fun h => ?_⟩
  exact ⟨uH_c h, u_c h, u'_c h, (hspec h).1, (hspec h).2, rfl⟩

/-- Measurability-free comparison for any two given homogeneous weak solutions of `L + B_t` and `L`
with the same initial datum `h ∈ H`: uses `w' s (v s) + v' s (w s) = B s (uB s) (v s)` a.e. so
no operator-norm strong-measurability assumption on `B` is needed. -/
private lemma perturbation_given_solutions_bound {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (h_dense : DenseRange ι)
    (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 2)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ c0 / 2)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)}
    (hB_norm : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ δ)
    {h : H} {uBH u0H : ℝ → H} {uB u0 : ℝ → V} {uB' u0' : ℝ → (V →L[ℝ] ℝ)}
    (huB_sol : IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b uBH uB uB')
    (hu0_sol : IsWeakParabolicEnergySolution ι L (fun _ => 0) (fun _ => 0) a b u0H u0 u0')
    (huB_a : uBH a = h) (hu0_a : u0H a = h) :
    let K : ℝ := max (Real.exp (4 * C0)) ((2 / c0) * Real.exp (4 * C0))
    let C₁ : ℝ := max (Real.sqrt (K * max 1 (2 / c0))) ((2 / c0) * Real.exp (4 * C0))
    ‖uBH b - u0H b‖ ≤ C₁ ^ 2 * δ * ‖h‖ := by
  intro K C₁
  have hB_half : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2 := fun t ht => (hB_norm t ht).trans hδ_le
  have h0_half : ∀ t ∈ Set.Icc a b, ‖(0 : V →L[ℝ] (V →L[ℝ] ℝ))‖ ≤ c0 / 2 := fun _ _ => by
    simp only [norm_zero]; linarith
  let g : H := uBH b - u0H b
  have hcoerc_flip : ∀ v : V, -(L.flip v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2 := fun v => by
    exact hcoerc v
  obtain ⟨zH, z, z', hz_sol, hz_a⟩ := exists_weak_parabolic_solution ι h_dense L.flip hC0 hc0
    hcoerc_flip hab aestronglyMeasurable_const h0_half g
  let rev : ℝ → ℝ := fun s => a + b - s
  have hrev_mp : MeasurePreserving rev (volume.restrict (Set.Icc a b))
      (volume.restrict (Set.Icc a b)) := by
    have h1 := Measure.measurePreserving_sub_left (volume : Measure ℝ) (a + b)
    have hpre : rev ⁻¹' Set.Icc a b = Set.Icc a b := by
      ext s
      simp only [Set.mem_preimage, Set.mem_Icc, rev]
      constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hemb : MeasurableEmbedding rev := (Homeomorph.subLeft (a + b)).measurableEmbedding
    have h2 := h1.restrict_preimage_emb hemb (Set.Icc a b)
    rwa [hpre] at h2
  have hrev_maps : Set.MapsTo rev (Set.Icc a b) (Set.Icc a b) := fun s hs =>
    ⟨by dsimp [rev]; linarith [hs.2], by dsimp [rev]; linarith [hs.1]⟩
  rcases hz_sol with ⟨hzH_cont, hz_meas, hz_sq, hzH_ae, hz'_meas, hz'_sq, hz_weak, hz'_eq⟩
  let vH : ℝ → H := fun s => zH (rev s)
  let v : ℝ → V := fun s => z (rev s)
  let v' : ℝ → (V →L[ℝ] ℝ) := fun s => -(z' (rev s))
  have hvH_cont : ContinuousOn vH (Set.Icc a b) :=
    hzH_cont.comp (continuous_const.sub continuous_id).continuousOn hrev_maps
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc a b)) :=
    hz_meas.comp_quasiMeasurePreserving hrev_mp.quasiMeasurePreserving
  have hv_sq : IntegrableOn (fun s => ‖v s‖ ^ 2) (Set.Icc a b) :=
    hrev_mp.integrable_comp_of_integrable hz_sq
  have hvH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), vH s = ι (v s) :=
    hrev_mp.quasiMeasurePreserving.tendsto_ae.eventually hzH_ae
  have hv'_meas : AEStronglyMeasurable v' (volume.restrict (Set.Icc a b)) :=
    (hz'_meas.comp_quasiMeasurePreserving hrev_mp.quasiMeasurePreserving).neg
  have hv'_sq : IntegrableOn (fun s => ‖v' s‖ ^ 2) (Set.Icc a b) := by
    change Integrable (fun s => ‖-(z' (rev s))‖ ^ 2) (volume.restrict (Set.Icc a b))
    simpa [Function.comp_def, norm_neg] using hrev_mp.integrable_comp_of_integrable hz'_sq
  have hv_weak : ∀ (x : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (vH t₂) (ι x) - inner ℝ (vH t₁) (ι x) = ∫ s in t₁..t₂, v' s x := by
    intro x t₁ t₂ ht₁ ht₂
    rw [show inner ℝ (vH t₂) (ι x) - inner ℝ (vH t₁) (ι x) =
      inner ℝ (zH (rev t₂)) (ι x) - inner ℝ (zH (rev t₁)) (ι x) from rfl,
      hz_weak x (rev t₁) (rev t₂) (hrev_maps ht₁) (hrev_maps ht₂)]
    symm
    change ∫ s in t₁..t₂, -(z' (a + b - s) x) = ∫ s in (rev t₁)..(rev t₂), z' s x
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left (fun y => z' y x) (a + b),
      show a + b - t₂ = rev t₂ from rfl, show a + b - t₁ = rev t₁ from rfl,
      intervalIntegral.integral_symm (rev t₁) (rev t₂), neg_neg]
  rcases huB_sol with ⟨huBH_cont, huB_meas, huB_sq, huBH_ae, huB'_meas, huB'_sq, huB_weak, huB'_eq⟩
  rcases hu0_sol with ⟨hu0H_cont, hu0_meas, hu0_sq, hu0H_ae, hu0'_meas, hu0'_sq, hu0_weak, hu0'_eq⟩
  let wH : ℝ → H := fun s => uBH s - u0H s
  let w : ℝ → V := fun s => uB s - u0 s
  let w' : ℝ → (V →L[ℝ] ℝ) := fun s => uB' s - u0' s
  have hwH_cont : ContinuousOn wH (Set.Icc a b) := huBH_cont.sub hu0H_cont
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Set.Icc a b)) := huB_meas.sub hu0_meas
  have hw_sq : IntegrableOn (fun s => ‖w s‖ ^ 2) (Set.Icc a b) := by
    simpa [w, one_smul, neg_smul, sub_eq_add_neg] using
      integrableOn_sq_linear_comb 1 (-1) huB_meas huB_sq hu0_meas hu0_sq
  have hwH_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), wH s = ι (w s) := by
    filter_upwards [huBH_ae, hu0H_ae] with s h1 h2
    simp [wH, w, h1, h2, map_sub]
  have hw'_meas : AEStronglyMeasurable w' (volume.restrict (Set.Icc a b)) :=
    huB'_meas.sub hu0'_meas
  have hw'_sq : IntegrableOn (fun s => ‖w' s‖ ^ 2) (Set.Icc a b) := by
    simpa [w', one_smul, neg_smul, sub_eq_add_neg] using
      integrableOn_sq_linear_comb 1 (-1) huB'_meas huB'_sq hu0'_meas hu0'_sq
  have hw_weak : ∀ (x : V) (t₁ t₂ : ℝ), t₁ ∈ Set.Icc a b → t₂ ∈ Set.Icc a b →
      inner ℝ (wH t₂) (ι x) - inner ℝ (wH t₁) (ι x) = ∫ s in t₁..t₂, w' s x := by
    intro x t₁ t₂ ht₁ ht₂
    let evX : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ x
    have hi1 : IntervalIntegrable (fun s => uB' s x) volume t₁ t₂ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
        (evX.integrable_comp (integrableOn_of_sq_integrable huB'_meas huB'_sq))).mono_set
          (by rw [Set.uIcc_of_le hab.le]; exact Set.uIcc_subset_Icc ht₁ ht₂)
    have hi2 : IntervalIntegrable (fun s => u0' s x) volume t₁ t₂ :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr
        (evX.integrable_comp (integrableOn_of_sq_integrable hu0'_meas hu0'_sq))).mono_set
          (by rw [Set.uIcc_of_le hab.le]; exact Set.uIcc_subset_Icc ht₁ ht₂)
    simp only [wH, w', inner_sub_left, sub_apply]
    rw [intervalIntegral.integral_sub hi1 hi2, ← huB_weak x t₁ t₂ ht₁ ht₂,
      ← hu0_weak x t₁ t₂ ht₁ ht₂]
    ring
  have hprod := weak_product_rule ι hab.le hwH_cont hw_meas hw_sq hwH_ae hw'_meas hw'_sq
    hw_weak hvH_cont hv_meas hv_sq hvH_ae hv'_meas hv'_sq hv_weak
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  have hLHS : inner ℝ (wH b) (vH b) - inner ℝ (wH a) (vH a) = ‖g‖ ^ 2 := by
    have hwa : wH a = 0 := by simp [wH, huB_a, hu0_a]
    have hwb : wH b = g := rfl
    have hvb : vH b = g := by simp [vH, rev, hz_a]
    rw [hwb, hvb, hwa, inner_zero_left, sub_zero, real_inner_self_eq_norm_sq]
  have hv'_eq : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), v' s = -(L.flip (v s)) := by
    have hae := hrev_mp.quasiMeasurePreserving.tendsto_ae.eventually hz'_eq
    filter_upwards [hae] with s hs
    dsimp [v', v]
    rw [hs]
    ext x
    simp
  have hae_integrand : (fun s => w' s (v s) + v' s (w s)) =ᵐ[volume.restrict (Set.Icc a b)]
      (fun s => B s (uB s) (v s)) := by
    filter_upwards [huB'_eq, hu0'_eq, hv'_eq] with s h1 h2 h3
    dsimp [w', w]
    rw [h1, h2, h3]
    simp only [sub_apply, add_apply, zero_apply, neg_apply, add_zero, map_sub,
      ContinuousLinearMap.flip_apply]
    ring
  have hint_eq : ∫ s in a..b, (w' s (v s) + v' s (w s)) =
      ∫ s in Set.Icc a b, B s (uB s) (v s) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
    exact integral_congr_ae hae_integrand
  have hB_meas_uv : AEStronglyMeasurable (fun s => B s (uB s) (v s))
      (volume.restrict (Set.Icc a b)) :=
    ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hw'_meas.prodMk hv_meas)).add
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hv'_meas.prodMk hw_meas))).congr hae_integrand
  have hprod_int : IntegrableOn (fun s => ‖uB s‖ * ‖v s‖) (Set.Icc a b) := by
    refine (huB_sq.add hv_sq).mono' (huB_meas.norm.mul hv_meas.norm) (ae_of_all _ fun s => ?_)
    change ‖‖uB s‖ * ‖v s‖‖ ≤ ‖uB s‖ ^ 2 + ‖v s‖ ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖uB s‖ - ‖v s‖)]
  have hB_abs_int : IntegrableOn (fun s => |B s (uB s) (v s)|) (Set.Icc a b) := by
    refine (hprod_int.const_mul δ).mono' (hB_meas_uv.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc |B s (uB s) (v s)| ≤ ‖B s (uB s)‖ * ‖v s‖ := (B s (uB s)).le_opNorm _
      _ ≤ (‖B s‖ * ‖uB s‖) * ‖v s‖ :=
          mul_le_mul_of_nonneg_right ((B s).le_opNorm _) (norm_nonneg _)
      _ ≤ (δ * ‖uB s‖) * ‖v s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hB_norm s hs) (norm_nonneg _)) (norm_nonneg _)
      _ = δ * (‖uB s‖ * ‖v s‖) := by ring
  have hB_int : IntegrableOn (fun s => B s (uB s) (v s)) (Set.Icc a b) :=
    hB_abs_int.mono' hB_meas_uv (ae_of_all _ fun s => le_of_eq (Real.norm_eq_abs _))
  have hle_abs : ∫ s in Set.Icc a b, B s (uB s) (v s) ≤
      ∫ s in Set.Icc a b, |B s (uB s) (v s)| :=
    integral_mono hB_int hB_abs_int fun s => le_abs_self _
  have hle_prod : ∫ s in Set.Icc a b, |B s (uB s) (v s)| ≤
      δ * ∫ s in Set.Icc a b, ‖uB s‖ * ‖v s‖ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hB_abs_int (hprod_int.const_mul δ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc |B s (uB s) (v s)| ≤ ‖B s (uB s)‖ * ‖v s‖ := (B s (uB s)).le_opNorm _
      _ ≤ (‖B s‖ * ‖uB s‖) * ‖v s‖ :=
          mul_le_mul_of_nonneg_right ((B s).le_opNorm _) (norm_nonneg _)
      _ ≤ (δ * ‖uB s‖) * ‖v s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hB_norm s hs) (norm_nonneg _)) (norm_nonneg _)
      _ = δ * (‖uB s‖ * ‖v s‖) := by ring
  have hcs : ∫ s in Set.Icc a b, ‖uB s‖ * ‖v s‖ ≤
      Real.sqrt (∫ s in Set.Icc a b, ‖uB s‖ ^ 2) *
        Real.sqrt (∫ s in Set.Icc a b, ‖v s‖ ^ 2) := by
    have h := integral_mul_le_sqrt_mul_sqrt measurableSet_Icc huB_meas.norm hv_meas.norm
      (by simpa [norm_norm] using huB_sq) (by simpa [norm_norm] using hv_sq)
    simpa only [abs_norm] using h
  have hv_sq_eq : ∫ s in Set.Icc a b, ‖v s‖ ^ 2 = ∫ s in Set.Icc a b, ‖z s‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hcomp := intervalIntegral.integral_comp_sub_left (fun s => ‖z s‖ ^ 2) (a + b)
      (a := a) (b := b)
    change (∫ s in a..b, ‖z (a + b - s)‖ ^ 2) = _
    rw [hcomp, show a + b - b = a by ring, show a + b - a = b by ring,
      intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  have hf0 : IntegrableOn (fun _ : ℝ => ‖(0 : V →L[ℝ] ℝ)‖ ^ 2) (Set.Icc a b) := by simp
  have hf0_sq : Real.sqrt (∫ _ in Set.Icc a b, ‖(0 : V →L[ℝ] ℝ)‖ ^ 2) = 0 := by simp
  have huB_l2 : Real.sqrt (∫ s in Set.Icc a b, ‖uB s‖ ^ 2) ≤ C₁ * ‖h‖ := by
    have ⟨_, hl2⟩ := weak_energy_part1 ι L hC0 hc0 hcoerc hab.le hlen hB_half hf0
      ⟨huBH_cont, huB_meas, huB_sq, huBH_ae, huB'_meas, huB'_sq, huB_weak, huB'_eq⟩
    change Real.sqrt (∫ s in Set.Icc a b, ‖uB s‖ ^ 2) ≤ C₁ * ‖h‖
    rw [huB_a, hf0_sq, add_zero] at hl2
    exact hl2
  have hz_l2 : Real.sqrt (∫ s in Set.Icc a b, ‖z s‖ ^ 2) ≤ C₁ * ‖g‖ := by
    have ⟨_, hl2⟩ := weak_energy_part1 ι L.flip hC0 hc0 hcoerc_flip hab.le hlen h0_half hf0
      ⟨hzH_cont, hz_meas, hz_sq, hzH_ae, hz'_meas, hz'_sq, hz_weak, hz'_eq⟩
    change Real.sqrt (∫ s in Set.Icc a b, ‖z s‖ ^ 2) ≤ C₁ * ‖g‖
    rw [hz_a, hf0_sq, add_zero] at hl2
    exact hl2
  have hsq_bound : ‖g‖ ^ 2 ≤ (C₁ ^ 2 * δ * ‖h‖) * ‖g‖ := by
    calc ‖g‖ ^ 2 = ∫ s in Set.Icc a b, B s (uB s) (v s) := by rw [← hLHS, hprod, hint_eq]
      _ ≤ ∫ s in Set.Icc a b, |B s (uB s) (v s)| := hle_abs
      _ ≤ δ * ∫ s in Set.Icc a b, ‖uB s‖ * ‖v s‖ := hle_prod
      _ ≤ δ * (Real.sqrt (∫ s in Set.Icc a b, ‖uB s‖ ^ 2) *
            Real.sqrt (∫ s in Set.Icc a b, ‖z s‖ ^ 2)) := by
          rw [← hv_sq_eq]
          exact mul_le_mul_of_nonneg_left hcs hδ_nn
      _ ≤ δ * ((C₁ * ‖h‖) * (C₁ * ‖g‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul huB_l2 hz_l2 (Real.sqrt_nonneg _) (by positivity)) hδ_nn
      _ = (C₁ ^ 2 * δ * ‖h‖) * ‖g‖ := by ring
  by_cases hg0 : ‖g‖ = 0
  · change ‖g‖ ≤ C₁ ^ 2 * δ * ‖h‖
    rw [hg0]
    positivity
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
    change ‖g‖ ≤ C₁ ^ 2 * δ * ‖h‖
    exact le_of_mul_le_mul_right (by simpa [sq] using hsq_bound) hg_pos

private lemma perturbation_opNorm_bound {H V : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (ι : V →L[ℝ] H) (h_dense : DenseRange ι)
    (L : V →L[ℝ] (V →L[ℝ] ℝ)) {C0 c0 : ℝ} (hC0 : 0 ≤ C0) (hc0 : 0 < c0)
    (hcoerc : ∀ v : V, -(L v v) + C0 * ‖ι v‖ ^ 2 ≥ c0 * ‖v‖ ^ 2)
    {a b : ℝ} (hab : a < b) (hlen : b - a ≤ 2)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ c0 / 2)
    {B : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)}
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Set.Icc a b)))
    (hB_norm : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ δ) :
    let K : ℝ := max (Real.exp (4 * C0)) ((2 / c0) * Real.exp (4 * C0))
    let C₁ : ℝ := max (Real.sqrt (K * max 1 (2 / c0))) ((2 / c0) * Real.exp (4 * C0))
    ∃ UB U0 : H →L[ℝ] H,
      (∀ h : H, ∃ (uBH : ℝ → H) (uB : ℝ → V) (uB' : ℝ → (V →L[ℝ] ℝ)),
        IsWeakParabolicEnergySolution ι L B (fun _ => 0) a b uBH uB uB' ∧
          uBH a = h ∧ uBH b = UB h) ∧
      (∀ h : H, ∃ (u0H : ℝ → H) (u0 : ℝ → V) (u0' : ℝ → (V →L[ℝ] ℝ)),
        IsWeakParabolicEnergySolution ι L (fun _ => 0) (fun _ => 0) a b u0H u0 u0' ∧
          u0H a = h ∧ u0H b = U0 h) ∧
      ‖UB - U0‖ ≤ C₁ ^ 2 * δ := by
  intro K C₁
  have hB_half : ∀ t ∈ Set.Icc a b, ‖B t‖ ≤ c0 / 2 := fun t ht => (hB_norm t ht).trans hδ_le
  have h0_half : ∀ t ∈ Set.Icc a b, ‖(0 : V →L[ℝ] (V →L[ℝ] ℝ))‖ ≤ c0 / 2 := fun _ _ => by
    simp only [norm_zero]; linarith
  obtain ⟨UB, _, hUB⟩ :=
    homogeneous_evolution_clm ι h_dense L hC0 hc0 hcoerc hab hlen hB_meas hB_half
  obtain ⟨U0, _, hU0⟩ := homogeneous_evolution_clm ι h_dense L hC0 hc0 hcoerc hab hlen
    aestronglyMeasurable_const h0_half
  refine ⟨UB, U0, hUB, hU0, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_⟩
  obtain ⟨uBH, uB, uB', huB_sol, huB_a, huB_b⟩ := hUB h
  obtain ⟨u0H, u0, u0', hu0_sol, hu0_a, hu0_b⟩ := hU0 h
  have hbound := perturbation_given_solutions_bound ι h_dense L hC0 hc0 hcoerc hab hlen
    hδ_nn hδ_le hB_norm huB_sol hu0_sol huB_a hu0_a
  simpa only [sub_apply, huB_b, hu0_b] using hbound

/-- Full unconditional weak-solution unit parabolic energy estimate (Section 13), exposing both
the measurability-free comparison for any given homogeneous weak solutions and existence of the
homogeneous evolution operators under `AEStronglyMeasurable B`. -/
theorem sec13_unit_parabolic_energy_estimate : Sec13UnitParabolicEnergyEstimateStatement := by
  intro C0 c0 hC0 hc0
  let K : ℝ := max (Real.exp (4 * C0)) ((2 / c0) * Real.exp (4 * C0))
  let C₁ : ℝ := max (Real.sqrt (K * max 1 (2 / c0))) ((2 / c0) * Real.exp (4 * C0))
  let C : ℝ := max C₁ (C₁ ^ 2)
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (mul_pos (by positivity) (Real.exp_pos _))
    (le_max_right _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₁_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun H V _ _ _ _ _ _ ι _ h_dense L hcoerc a b hab hlen => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro B f uH u u' hB hf _ hsol
    have ⟨hsup, hl2⟩ := weak_energy_part1 ι L hC0 hc0 hcoerc hab hlen hB hf hsol
    have hC₁_le : C₁ ≤ C := le_max_left _ _
    have hrhs_nn : 0 ≤ ‖uH a‖ + Real.sqrt (∫ s in Set.Icc a b, ‖f s‖ ^ 2) :=
      add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine ⟨fun t ht => (hsup t ht).trans (mul_le_mul_of_nonneg_right hC₁_le hrhs_nn), ?_⟩
    exact hl2.trans (mul_le_mul_of_nonneg_right hC₁_le hrhs_nn)
  · intro δ hδ_nn hδ_le B hB_norm h uBH u0H uB u0 uB' u0' huB_sol hu0_sol huB_a hu0_a
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [huB_a, hu0_a, sub_self, norm_zero]
      positivity
    · have hbound := perturbation_given_solutions_bound ι h_dense L hC0 hc0 hcoerc hlt hlen
        hδ_nn hδ_le hB_norm huB_sol hu0_sol huB_a hu0_a
      have hC_sq_le : C₁ ^ 2 ≤ C := le_max_right _ _
      exact hbound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_sq_le hδ_nn) (norm_nonneg h))
  · intro δ hδ_nn hδ_le B hB_meas hB_norm
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have ha_sol : ∀ (B₀ : ℝ → V →L[ℝ] (V →L[ℝ] ℝ)) (h : H),
          IsWeakParabolicEnergySolution ι L B₀ (fun _ => 0) a a
            (fun _ => h) (fun _ => 0) (fun _ => 0) := by
        intro B₀ h
        have hzero : volume (Set.Icc a a) = 0 := by simp
        have hres : volume.restrict (Set.Icc a a) = 0 := Measure.restrict_eq_zero.mpr hzero
        refine ⟨continuousOn_const, aestronglyMeasurable_const, by simp, ?_,
          aestronglyMeasurable_const, by simp, ?_, ?_⟩
        · rw [hres, ae_zero]
          exact Filter.eventually_bot
        · intro x t₁ t₂ ht₁ ht₂
          have ht₁' : t₁ = a := le_antisymm ht₁.2 ht₁.1
          have ht₂' : t₂ = a := le_antisymm ht₂.2 ht₂.1
          subst ht₁' ht₂'
          simp
        · rw [hres, ae_zero]
          exact Filter.eventually_bot
      refine ⟨ContinuousLinearMap.id ℝ H, ContinuousLinearMap.id ℝ H,
        fun h => ⟨fun _ => h, fun _ => 0, fun _ => 0, ha_sol B h, rfl, rfl⟩,
        fun h => ⟨fun _ => h, fun _ => 0, fun _ => 0, ha_sol (fun _ => 0) h, rfl, rfl⟩, ?_⟩
      simp only [sub_self, norm_zero]
      exact mul_nonneg hC_pos.le hδ_nn
    · obtain ⟨UB, U0, hUB, hU0, hdiff⟩ := perturbation_opNorm_bound ι h_dense L hC0 hc0
        hcoerc hlt hlen hδ_nn hδ_le hB_meas hB_norm
      have hC_sq_le : C₁ ^ 2 ≤ C := le_max_right _ _
      exact ⟨UB, U0, hUB, hU0, hdiff.trans (mul_le_mul_of_nonneg_right hC_sq_le hδ_nn)⟩

end GenericTypeI
