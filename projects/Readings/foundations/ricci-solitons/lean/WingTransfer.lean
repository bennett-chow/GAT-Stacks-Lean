/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Two integral estimates for the steady volume calculation

The first estimate controls the contribution of a terminal interval of
a minimizing segment. The second uses the integrated divergence identity
for the horizontal antiderivative. Geometric comparison, the scalar
curvature asymptotic and the divergence identity are separate inputs.
-/

open MeasureTheory Set Filter Topology Real

namespace RicciFlow.Geometry.WingTransfer

-- BEGIN READER time_in_window
theorem time_in_window {l : ℝ} (hl : 0 ≤ l) (s k : ℝ) :
    (∫ r, (Icc s (s + l)).indicator (fun _ => k) r) = l * k := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc]
  simp [max_eq_left hl]
-- END READER time_in_window

-- BEGIN READER sweep
theorem sweep {l : ℝ} (hl : 0 ≤ l) {g : ℝ → ℝ} (hm : Measurable g) (hi : Integrable g) :
    (∫ r, ∫ s in Icc (r - l) r, g s) = l * ∫ s, g s := by
  let f (s r : ℝ) := (Icc s (s + l)).indicator (fun _ => g s) r
  have hf : Measurable (Function.uncurry f) := by
    let D := {z : ℝ × ℝ | z.1 ≤ z.2 ∧ z.2 ≤ z.1 + l}
    have hD : MeasurableSet D :=
      (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const l))
    change Measurable (D.indicator (fun z => g z.1))
    exact (hm.comp measurable_fst).indicator hD
  have hint : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · refine Eventually.of_forall fun s => ?_
      change Integrable ((Icc s (s + l)).indicator fun _ => g s) volume
      exact (integrableOn_const (C := g s) measure_Icc_lt_top.ne).integrable_indicator
        measurableSet_Icc
    · have hn (s : ℝ) : (∫ r, ‖f s r‖) = l * ‖g s‖ := by
        simpa only [f, norm_indicator_eq_indicator_norm] using time_in_window hl s ‖g s‖
      exact (hi.norm.const_mul l).congr (Eventually.of_forall fun s => (hn s).symm)
  calc
    _ = ∫ r, ∫ s, f s r := by
      apply integral_congr_ae
      refine Eventually.of_forall fun r => ?_
      dsimp only
      rw [← integral_indicator (f := g) measurableSet_Icc]
      apply integral_congr_ae
      refine Eventually.of_forall fun s => ?_
      have h : s ∈ Icc (r - l) r ↔ r ∈ Icc s (s + l) := by
        simp only [mem_Icc, sub_le_iff_le_add, and_comm]
      simp [f, indicator, h]
    _ = ∫ s, ∫ r, f s r := (integral_integral_swap hint).symm
    _ = _ := by
      simp_rw [f, time_in_window hl]
      exact integral_const_mul l g
-- END READER sweep

-- BEGIN READER radial_rate
theorem radial_rate {T V I C K : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (hV : V ≤ K * T ^ 2) (hI : I ≤ K * T) :
    ((2 * √T / T + 4 * C / √T) * V + 4 * C * (√T * I)) / T ^ 2 ≤
      (2 + 8 * C) * K / √T := by
  have hs := Real.sqrt_pos.mpr hT
  calc
    _ ≤ ((2 * √T / T + 4 * C / √T) * (K * T ^ 2) +
          4 * C * (√T * (K * T))) / T ^ 2 := by gcongr
    _ = _ := by
      field_simp
      rw [Real.sq_sqrt hT.le]
      ring
-- END READER radial_rate

-- BEGIN READER radial_limit
theorem radial_limit {A V I : ℝ → ℝ} {C K : ℝ} (hC : 0 ≤ C)
    (hV : ∀ᶠ t in atTop, V t ≤ K * t ^ 2) (hI : ∀ᶠ t in atTop, I t ≤ K * t)
    (hA : ∀ᶠ t in atTop, 0 ≤ A t ∧ A t ≤
      (2 * √t / t + 4 * C / √t) * V t + 4 * C * (√t * I t)) :
    Tendsto (fun t => A t / t ^ 2) atTop (𝓝 0) := by
  refine tendsto_const_nhds.squeeze'
    (tendsto_const_nhds (x := (2 + 8 * C) * K) |>.div_atTop tendsto_sqrt_atTop) ?_ ?_
  · filter_upwards [hA] with t ht
    exact div_nonneg ht.1 (sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hV, hI, hA] with t ht hv hi ha
    exact (div_le_div_of_nonneg_right ha.2 (sq_nonneg _)).trans (radial_rate ht hC hv hi)
-- END READER radial_limit

-- BEGIN READER error_density
theorem error_density {h d r f e C K : ℝ} (hk : 0 ≤ K)
    (hr : 0 ≤ r) (he : 0 ≤ e) (hf : 0 ≤ f) (hf' : f ≤ C)
    (hh : |h| ≤ K) (hd : |d| ≤ K) :
    |h * r + 2 * d * (e + f * r)| ≤ (K + 2 * K * C) * r + 2 * K * e := by
  calc
    _ ≤ |h * r| + |2 * d * (e + f * r)| := abs_add_le _ _
    _ = |h| * r + 2 * |d| * (e + f * r) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by positivity : 0 ≤ e + f * r)]
    _ ≤ K * r + 2 * K * (e + C * r) := by gcongr
    _ = _ := by ring
-- END READER error_density

variable {X : Type*} [MeasurableSpace X]

-- BEGIN READER divergence_error
theorem divergence_error {μ : Measure X} {h d R F E G : X → ℝ} {C K : ℝ}
    (hk : 0 ≤ K)
    (hb : ∀ᵐ x ∂μ, 0 ≤ R x ∧ 0 ≤ E x ∧ 0 ≤ F x ∧ F x ≤ C ∧
      |h x| ≤ K ∧ |d x| ≤ K)
    (ir : Integrable R μ) (ie : Integrable E μ)
    (ih : Integrable h μ) (ig : Integrable G μ)
    (idiv : Integrable (fun x => G x - h x * (1 - R x) +
      2 * d x * (E x + F x * R x)) μ)
    (hdiv : (∫ x, G x - h x * (1 - R x) + 2 * d x * (E x + F x * R x) ∂μ) = 0) :
    |(∫ x, h x ∂μ) - ∫ x, G x ∂μ| ≤
      (K + 2 * K * C) * (∫ x, R x ∂μ) + 2 * K * ∫ x, E x ∂μ := by
  erw [← integral_sub ih ig, ← add_zero (∫ x, h x - G x ∂μ), ← hdiv,
    ← integral_add (ih.sub ig) idiv, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (ir.const_mul _) (ie.const_mul _)]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (((ih.sub ig).add idiv).abs)
    ((ir.const_mul _).add (ie.const_mul _))
  filter_upwards [hb] with x hx
  obtain ⟨hr, he, hf, hf', hh, hd⟩ := hx
  simp only [Pi.add_apply, Pi.sub_apply]
  convert error_density hk hr he hf hf' hh hd using 2
  ring
-- END READER divergence_error

-- BEGIN READER transfer
theorem transfer {μ : ℝ → Measure X} {h d R F E G : ℝ → X → ℝ} {C K a : ℝ}
    (hk : 0 ≤ K)
    (hb : ∀ᶠ t in atTop, ∀ᵐ x ∂μ t, 0 ≤ R t x ∧ 0 ≤ E t x ∧ 0 ≤ F t x ∧
      F t x ≤ C ∧ |h t x| ≤ K ∧ |d t x| ≤ K)
    (hi : ∀ᶠ t in atTop, Integrable (R t) (μ t) ∧ Integrable (E t) (μ t) ∧
      Integrable (h t) (μ t) ∧ Integrable (G t) (μ t))
    (div : ∀ᶠ t in atTop,
      let D := fun x =>
        G t x - h t x * (1 - R t x) + 2 * d t x * (E t x + F t x * R t x)
      Integrable D (μ t) ∧ (∫ x, D x ∂μ t) = 0)
    (hr : Tendsto (fun t => ∫ x, R t x ∂μ t) atTop (𝓝 0))
    (he : Tendsto (fun t => ∫ x, E t x ∂μ t) atTop (𝓝 0))
    (hg : Tendsto (fun t => ∫ x, G t x ∂μ t) atTop (𝓝 a)) :
    Tendsto (fun t => ∫ x, h t x ∂μ t) atTop (𝓝 a) := by
  have hz := (hr.const_mul (K + 2 * K * C)).add (he.const_mul (2 * K))
  simp only [mul_zero, add_zero] at hz
  have hd : Tendsto (fun t => (∫ x, h t x ∂μ t) - ∫ x, G t x ∂μ t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hz (Eventually.of_forall fun t => abs_nonneg _) ?_
    filter_upwards [hb, hi, div] with t ht it dt
    exact divergence_error hk ht it.1 it.2.1 it.2.2.1 it.2.2.2 dt.1 dt.2
  simpa only [sub_add_cancel, zero_add] using hd.add hg
-- END READER transfer

end RicciFlow.Geometry.WingTransfer
