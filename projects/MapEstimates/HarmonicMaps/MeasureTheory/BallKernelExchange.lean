/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Ball-kernel exchange with the original stopping cutoff

Tonelli retains the exact original-center mass. A two-Lipschitz cutoff
transports to a factor-three band, not the original cutoff.
Source: Chow--Jiang--Naber, v49 Chapter8, `e:annular:beta_control13`.
-/

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace MeasureTheory
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Integrating a nonnegative ball integral over a set of centers weights each
point by the measure of the original center set in the ball around that point.
The center set remains unchanged, including any stopping-radius condition. -/
theorem setLIntegral_lintegral_ball_eq
    (μ : Measure E) [SFinite μ] (A : Set E)
    (D : E → ℝ≥0∞) (hD : Measurable D) (r : ℝ) :
    (∫⁻ x in A, ∫⁻ y in ball x r, D y ∂μ ∂μ) =
      ∫⁻ y, D y * μ (A ∩ ball y r) ∂μ := by
  classical
  let F : E → E → ℝ≥0∞ := fun x y => if dist y x < r then D y else 0
  have hF : Measurable (Function.uncurry F) := by
    exact (hD.comp measurable_snd).ite
      (measurableSet_lt (by fun_prop) measurable_const) measurable_const
  have hleft (x : E) : (∫⁻ y, F x y ∂μ) = ∫⁻ y in ball x r, D y ∂μ := by
    simpa only [F, Set.indicator_apply, mem_ball] using
      (lintegral_indicator measurableSet_ball D (μ := μ))
  have hright (y : E) : (∫⁻ x, F x y ∂μ.restrict A) =
      D y * μ (A ∩ ball y r) := by
    have heq : (fun x => F x y) = (ball y r).indicator (fun _ => D y) := by
      funext x
      simp only [F, Set.indicator_apply, mem_ball, dist_comm]
    rw [heq, lintegral_indicator measurableSet_ball,
      lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply measurableSet_ball, inter_comm]
  calc
    _ = ∫⁻ x in A, ∫⁻ y, F x y ∂μ ∂μ := by simp only [hleft]
    _ = ∫⁻ y, ∫⁻ x in A, F x y ∂μ ∂μ :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by simp only [hright]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- A two-Lipschitz stopping radius can grow by less than two ball radii.
The strict source cutoff therefore implies a strict factor-three cutoff. -/
theorem _root_.LipschitzWith.stopping_lt_three_mul_of_mem_ball
    {c : E → ℝ} (hc : LipschitzWith 2 c) {x y : E} {r : ℝ}
    (hx : c x < r) (hy : y ∈ ball x r) : c y < 3 * r := by
  have hh : c y ≤ c x + 2 * dist y x := by
    have hd := hc.dist_le_mul y x
    rw [Real.dist_eq] at hd
    have hs := (le_abs_self (c y - c x)).trans hd
    norm_num only [NNReal.coe_ofNat] at hs
    linarith only [hs]
  have hy' : dist y x < r := hy
  linarith only [hh, hx, hy']

omit [BorelSpace E] [SecondCountableTopology E] in
/-- If no point satisfies the transported cutoff, the original-center weight
vanishes; its empty-set value must not be bounded by a negative energy drop. -/
theorem measure_active_ball_eq_zero_of_cutoff_ge
    (μ : Measure E) (A : Set E) {c : E → ℝ} (hc : LipschitzWith 2 c)
    {y : E} {r : ℝ} (hy : 3 * r ≤ c y) :
    μ ((A ∩ {x | c x < r}) ∩ ball y r) = 0 := by
  have he : (A ∩ {x | c x < r}) ∩ ball y r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨_hxA, hxc⟩, hxy⟩
    have hh := hc.stopping_lt_three_mul_of_mem_ball hxc
      (show y ∈ ball x r by simpa only [mem_ball, dist_comm] using hxy)
    exact (not_lt_of_ge hy) hh
  rw [he, measure_empty]

end MeasureTheory

namespace MeasureTheory
open Set Metric
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The exact exchanged center weight has mass at most M and is supported
on the enlarged spatial ball and the transported factor-three stopping band.
The support hypothesis concerns the measure itself, not an arbitrary set
restriction falsely assumed to have almost-everywhere membership. -/
theorem lintegral_active_ball_integral_le
    (μ : Measure E) [SFinite μ] {T : Set E} (hT : ∀ᵐ y ∂μ, y ∈ T)
    {c : E → ℝ} (hc : LipschitzWith 2 c) (z : E) (R r : ℝ)
    (D : E → ℝ≥0∞) (hD : Measurable D) (M : ℝ≥0∞)
    (hmass : ∀ y ∈ T ∩ ball z (R + r), μ (ball y r) ≤ M) :
    (∫⁻ x in ball z R ∩ {x | c x < r},
      ∫⁻ y in ball x r, D y ∂μ ∂μ) ≤
      M * ∫⁻ y in ball z (R + r) ∩ {y | c y < 3 * r}, D y ∂μ := by
  classical
  let A : Set E := ball z R ∩ {x | c x < r}
  let S : Set E := ball z (R + r) ∩ {y | c y < 3 * r}
  have hS : MeasurableSet S := measurableSet_ball.inter
    (measurableSet_lt hc.continuous.measurable measurable_const)
  have hzero {y : E} (hy : y ∉ S) : μ (A ∩ ball y r) = 0 := by
    have he : A ∩ ball y r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨⟨hxz, hxc⟩, hxy⟩
      apply hy
      have hyx : y ∈ ball x r := by simpa only [mem_ball, dist_comm] using hxy
      refine ⟨?_, hc.stopping_lt_three_mul_of_mem_ball hxc hyx⟩
      calc
        dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
        _ < r + R := add_lt_add hyx hxz
        _ = R + r := add_comm _ _
    rw [he, measure_empty]
  have hpoint : ∀ᵐ y ∂μ, D y * μ (A ∩ ball y r) ≤ M * S.indicator D y := by
    filter_upwards [hT] with y hyT
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      have hm : μ (A ∩ ball y r) ≤ M :=
        (measure_mono inter_subset_right).trans (hmass y ⟨hyT, hy.1⟩)
      simpa only [mul_comm] using mul_le_mul_right hm (D y)
    · rw [hzero hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]
  calc
    _ = ∫⁻ y, D y * μ (A ∩ ball y r) ∂μ :=
      setLIntegral_lintegral_ball_eq μ A D hD r
    _ ≤ ∫⁻ y, M * S.indicator D y ∂μ := lintegral_mono_ae hpoint
    _ = M * ∫⁻ y in S, D y ∂μ := by
      rw [lintegral_const_mul M (hD.indicator hS), lintegral_indicator hS]

end MeasureTheory

end

/-!
## Radius-normalized integration on the same measure

An explicit rough-growth input controls overlap and retains the enlarged
spatial mass. No finiteness of the desired integral is assumed.
-/

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace MeasureTheory

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem measurable_lintegral_moving_ball_kernel
    (μ : Measure E) [SFinite μ] {W : E → ℝ → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W)) (b : ℝ) :
    Measurable (fun p : E × ℝ => ∫⁻ z in ball p.1 (b * p.2), W z p.2 ∂μ) := by
  classical
  let F := fun (p : E × ℝ) (z : E) =>
    if dist z p.1 < b * p.2 then W z p.2 else 0
  have hF : Measurable (Function.uncurry F) := by
    apply (hW.comp (by fun_prop : Measurable
      (fun p : (E × ℝ) × E => (p.2, p.1.2)))).ite
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
    · exact measurable_const
  have hI : Measurable (fun p : E × ℝ => ∫⁻ z, F p z ∂μ) :=
    hF.lintegral_prod_right
  have hid (p : E × ℝ) : (∫⁻ z, F p z ∂μ) =
      ∫⁻ z in ball p.1 (b * p.2), W z p.2 ∂μ := by
    simpa only [F, Set.indicator_apply, mem_ball] using
      (lintegral_indicator measurableSet_ball (fun z => W z p.2) (μ := μ))
  simpa only [hid] using hI

private theorem setLIntegral_lintegral_ball_le_expanded
    (μ : Measure E) [SFinite μ] {T : Set E} (hT : ∀ᵐ z ∂μ, z ∈ T)
    (x₀ : E) (R t : ℝ) (W : E → ℝ≥0∞) (hW : Measurable W) (M : ℝ≥0∞)
    (hmass : ∀ z ∈ T ∩ ball x₀ (R + t), μ (ball z t) ≤ M) :
    (∫⁻ x in ball x₀ R, ∫⁻ z in ball x t, W z ∂μ ∂μ) ≤
      M * ∫⁻ z in ball x₀ (R + t), W z ∂μ := by
  classical
  let S := ball x₀ (R + t)
  have hzero {z : E} (hz : z ∉ S) : μ (ball x₀ R ∩ ball z t) = 0 := by
    have he : ball x₀ R ∩ ball z t = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hxz⟩
      apply hz
      have hzx : dist z x < t := by simpa only [mem_ball, dist_comm] using hxz
      calc
        dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle _ _ _
        _ < t + R := add_lt_add hzx hx
        _ = R + t := add_comm _ _
    rw [he, measure_empty]
  have hp : ∀ᵐ z ∂μ,
      W z * μ (ball x₀ R ∩ ball z t) ≤ M * S.indicator W z := by
    filter_upwards [hT] with z hzT
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      have hm : μ (ball x₀ R ∩ ball z t) ≤ M :=
        (measure_mono inter_subset_right).trans (hmass z ⟨hzT, hz⟩)
      simpa only [mul_comm] using mul_le_mul_right hm (W z)
    · rw [hzero hz, Set.indicator_of_notMem hz, mul_zero, mul_zero]
  calc
    _ = ∫⁻ z, W z * μ (ball x₀ R ∩ ball z t) ∂μ :=
      setLIntegral_lintegral_ball_eq μ (ball x₀ R) W hW t
    _ ≤ ∫⁻ z, M * S.indicator W z ∂μ := lintegral_mono_ae hp
    _ = _ := by
      rw [lintegral_const_mul M (hW.indicator measurableSet_ball),
        lintegral_indicator measurableSet_ball]

/-- The radius normalization cancels the rough growth factor before radius
integration. This is still an extended inequality and retains one spatial
integral over the expanded ball. -/
theorem lintegral_normalized_ball_kernel_le
    (μ : Measure E) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    {T : Set E} (hT : ∀ᵐ z ∂μ, z ∈ T)
    {W : E → ℝ → ℝ≥0∞} (hW : Measurable (Function.uncurry W))
    (x₀ : E) (R ρ : ℝ) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) (B : ℝ≥0)
    (hmass : ∀ z ∈ T ∩ ball x₀ (R + b * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (b * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (b * r) ^ k) :
    (∫⁻ x in ball x₀ R, ∫⁻ r in Ioc 0 ρ,
      (ENNReal.ofReal r ^ k)⁻¹ * (∫⁻ z in ball x (b * r), W z r ∂μ) ∂ν ∂μ) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal b ^ k *
        ∫⁻ z in ball x₀ (R + b * ρ), ∫⁻ r in Ioc 0 ρ, W z r ∂ν ∂μ := by
  let S := ball x₀ (R + b * ρ)
  have hkernel := measurable_lintegral_moving_ball_kernel μ hW b
  have hG : Measurable (fun p : E × ℝ =>
      (ENNReal.ofReal p.2 ^ k)⁻¹ *
        (∫⁻ z in ball p.1 (b * p.2), W z p.2 ∂μ)) := by
    exact (by fun_prop : Measurable
      (fun p : E × ℝ => (ENNReal.ofReal p.2 ^ k)⁻¹)).mul hkernel
  have hC : (B : ℝ≥0∞) * ENNReal.ofReal b ^ k ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hstep (r : ℝ) (hr : r ∈ Ioc 0 ρ) :
      (∫⁻ x in ball x₀ R, (ENNReal.ofReal r ^ k)⁻¹ *
        (∫⁻ z in ball x (b * r), W z r ∂μ) ∂μ) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal b ^ k * ∫⁻ z in S, W z r ∂μ := by
    have hpow0 : ENNReal.ofReal r ^ k ≠ 0 :=
      pow_ne_zero k (ENNReal.ofReal_pos.mpr hr.1).ne'
    have hpowtop : ENNReal.ofReal r ^ k ≠ ∞ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hsub : ball x₀ (R + b * r) ⊆ S :=
      ball_subset_ball (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2 hb))
    have hball := setLIntegral_lintegral_ball_le_expanded μ hT x₀ R (b * r)
      (fun z => W z r) (hW.comp measurable_prodMk_right)
      ((B : ℝ≥0∞) * ENNReal.ofReal (b * r) ^ k)
      (fun z hz => hmass z ⟨hz.1, hsub hz.2⟩ r hr)
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hpow0)]
    calc
      _ ≤ (ENNReal.ofReal r ^ k)⁻¹ *
          ((B : ℝ≥0∞) * ENNReal.ofReal (b * r) ^ k *
            ∫⁻ z in ball x₀ (R + b * r), W z r ∂μ) :=
        mul_le_mul' le_rfl hball
      _ ≤ (ENNReal.ofReal r ^ k)⁻¹ *
          ((B : ℝ≥0∞) * ENNReal.ofReal (b * r) ^ k * ∫⁻ z in S, W z r ∂μ) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono_set hsub))
      _ = _ := by
        rw [ENNReal.ofReal_mul hb, mul_pow]
        calc
          _ = ((B : ℝ≥0∞) * ENNReal.ofReal b ^ k) *
              ((ENNReal.ofReal r ^ k)⁻¹ * ENNReal.ofReal r ^ k) *
                ∫⁻ z in S, W z r ∂μ := by ac_rfl
          _ = _ := by rw [ENNReal.inv_mul_cancel hpow0 hpowtop, mul_one]
  calc
    _ = ∫⁻ r in Ioc 0 ρ, ∫⁻ x in ball x₀ R,
        (ENNReal.ofReal r ^ k)⁻¹ *
          (∫⁻ z in ball x (b * r), W z r ∂μ) ∂μ ∂ν :=
      lintegral_lintegral_swap hG.aemeasurable
    _ ≤ ∫⁻ r in Ioc 0 ρ,
        (B : ℝ≥0∞) * ENNReal.ofReal b ^ k * ∫⁻ z in S, W z r ∂μ ∂ν :=
      setLIntegral_mono' measurableSet_Ioc hstep
    _ = (B : ℝ≥0∞) * ENNReal.ofReal b ^ k *
        ∫⁻ r in Ioc 0 ρ, ∫⁻ z in S, W z r ∂μ ∂ν :=
      lintegral_const_mul' _ _ hC
    _ = _ := by
      congr 1
      exact lintegral_lintegral_swap (hW.comp measurable_swap).aemeasurable

/-- A pointwise radius-profile estimate is integrated against the same spatial
measure. In applications the profile estimate comes from stationary energy
pinching; it is not an assumed coherence or local-mass bound. -/
theorem lintegral_normalized_ball_kernel_le_of_window
    (μ : Measure E) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    {T : Set E} (hT : ∀ᵐ z ∂μ, z ∈ T)
    {W : E → ℝ → ℝ≥0∞} (hW : Measurable (Function.uncurry W))
    (x₀ : E) (R ρ : ℝ) {b : ℝ} (hb : 0 ≤ b) (k : ℕ) (B : ℝ≥0) (Q : ℝ≥0∞)
    (hmass : ∀ z ∈ T ∩ ball x₀ (R + b * ρ), ∀ r ∈ Ioc 0 ρ,
      μ (ball z (b * r)) ≤ (B : ℝ≥0∞) * ENNReal.ofReal (b * r) ^ k)
    (hwindow : ∀ᵐ z ∂μ.restrict (ball x₀ (R + b * ρ)),
      (∫⁻ r in Ioc 0 ρ, W z r ∂ν) ≤ Q) :
    (∫⁻ x in ball x₀ R, ∫⁻ r in Ioc 0 ρ,
      (ENNReal.ofReal r ^ k)⁻¹ * (∫⁻ z in ball x (b * r), W z r ∂μ) ∂ν ∂μ) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal b ^ k * Q * μ (ball x₀ (R + b * ρ)) := by
  refine (lintegral_normalized_ball_kernel_le μ ν hT hW x₀ R ρ hb k B hmass).trans ?_
  calc
    _ ≤ (B : ℝ≥0∞) * ENNReal.ofReal b ^ k *
        ∫⁻ _z in ball x₀ (R + b * ρ), Q ∂μ :=
      mul_le_mul' le_rfl (lintegral_mono_ae hwindow)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]; ac_rfl

end MeasureTheory
end
