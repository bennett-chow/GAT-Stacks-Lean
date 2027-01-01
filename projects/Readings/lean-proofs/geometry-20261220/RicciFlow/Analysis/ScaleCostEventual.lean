/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Analysis.ScaleCostConsumer
import RicciFlow.Geometry.Metric.RicciSoliton.GaussianLoss

/-! # Step 3: the consumer chain under eventual hypotheses

Let `p, f ≥ 0` be measurable on a σ-finite measure space and write
`Z_p(T) = ∫ p e^{-f/T} dμ`. Suppose that, for all large `T`, `Y` is differentiable at `T`,
`Y(T) ≥ 0` and `Y'(T) ≤ e(T) - d · Z_p(T)/T²`, where `d > 0` and `e` is integrable near `∞`.
If the Gaussian slice `p e^{-f/T}` is integrable for arbitrarily large `T`, then `Y` has a
nonnegative limit, `p/(1+f)` is integrable, and `Z_p(T)/T → 0`.

This is the refinement suggested in the review of `tendsto_and_integrable_div_one_add`: no
right continuity at `4` is needed, and the hypotheses are only eventual.

* For `0 < T ≤ s` and `f ≥ 0`, `0 ≤ p e^{-f/T} ≤ p e^{-f/s}`, so one integrable slice at `s`
  makes every slice at a smaller scale integrable. Integrable slices at arbitrarily large
  scales therefore make every slice at a positive scale integrable.
* Past the thresholds, at a point `a ≥ 4`, `Y` is differentiable, hence continuous, and
  `tendsto_and_integrableOn_div_sq` gives the limit and `Z_p/T² ∈ L¹(a, ∞)`.
* On `(4, a]`, `0 ≤ Z_p(T)/T² ≤ Z_p(a)/16`; joining the two intervals,
  `integrable_div_one_add_of_scale` gives `p/(1+f) ∈ L¹`, and `gaussian_loss_sublinear`
  gives `Z_p(T)/T → 0`.
-/

namespace RicciFlow.Analysis

open MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

omit [MeasurableSpace X] in
/-- A Gaussian slice at scale `s` dominates every slice at a smaller positive scale. -/
private lemma slice_le {p f : X → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hf0 : ∀ x, 0 ≤ f x)
    {T s : ℝ} (hT : 0 < T) (hTs : T ≤ s) (x : X) :
    p x * Real.exp (-(f x / T)) ≤ p x * Real.exp (-(f x / s)) := by
  gcongr
  · exact hp0 x
  · exact hf0 x

/-- Integrable slices at arbitrarily large scales make every positive-scale slice integrable. -/
private lemma integrable_slice_of_frequently {p f : X → ℝ} (hp : Measurable p)
    (hf : Measurable f) (hp0 : ∀ x, 0 ≤ p x) (hf0 : ∀ x, 0 ≤ f x)
    (hslice : ∃ᶠ T in atTop, Integrable (fun x => p x * Real.exp (-(f x / T))) μ)
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun x => p x * Real.exp (-(f x / T))) μ := by
  obtain ⟨s, hs, hTs⟩ := (hslice.and_eventually (eventually_ge_atTop T)).exists
  refine hs.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp0 x) (Real.exp_pos _).le)]
  exact slice_le hp0 hf0 hT hTs x

/-- Eventual form of the steps 1–3 consumer. If, for all large `T`, `Y ≥ 0` is
differentiable with `Y' ≤ e - d · (∫ p e^{-f/T} dμ)/T²`, where `d > 0` and `e` is integrable
near `∞`, and the slices `p e^{-f/T}` are integrable at arbitrarily large scales, then `Y` has
a nonnegative limit, `p/(1+f)` is integrable and `(∫ p e^{-f/T} dμ)/T → 0`. -/
theorem tendsto_and_sublinear_of_eventually [SFinite μ] {Y Y' e : ℝ → ℝ} {p f : X → ℝ}
    {d : ℝ} (hp : Measurable p) (hf : Measurable f) (hp0 : ∀ x, 0 ≤ p x)
    (hf0 : ∀ x, 0 ≤ f x) (hd0 : 0 < d)
    (hev : ∀ᶠ T in atTop, HasDerivAt Y (Y' T) T ∧
      Y' T ≤ e T - d * ((∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T ^ 2) ∧ 0 ≤ Y T)
    (he : IntegrableAtFilter e atTop)
    (hslice : ∃ᶠ T in atTop, Integrable (fun x => p x * Real.exp (-(f x / T))) μ) :
    (∃ L, 0 ≤ L ∧ Tendsto Y atTop (𝓝 L)) ∧
      Integrable (fun x => p x / (1 + f x)) μ ∧
      Tendsto (fun T => (∫ x, p x * Real.exp (-(f x / T)) ∂μ) / T) atTop (𝓝 0) := by
  set Z : ℝ → ℝ := fun T => ∫ x, p x * Real.exp (-(f x / T)) ∂μ with hZdef
  have hint : ∀ T : ℝ, 0 < T → Integrable (fun x => p x * Real.exp (-(f x / T))) μ :=
    fun T hT => integrable_slice_of_frequently hp hf hp0 hf0 hslice hT
  have hZ0 : ∀ T, 0 ≤ Z T := fun _ =>
    integral_nonneg fun x => mul_nonneg (hp0 x) (Real.exp_pos _).le
  have hZm : Measurable Z := measurable_gaussian_integral hp hf
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  obtain ⟨S, hS, heS⟩ := he
  obtain ⟨b, hb⟩ := mem_atTop_sets.1 hS
  set a : ℝ := max N (max b 4) with hadef
  have haN : N ≤ a := le_max_left _ _
  have hab : b ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have ha4 : 4 ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  -- step 1 on `(a, ∞)`
  obtain ⟨hL, hIa⟩ := tendsto_and_integrableOn_div_sq (P := Z) hd0
    (fun T hT => (hN T (haN.trans (le_of_lt hT))).1)
    (hN a haN).1.continuousAt.continuousWithinAt
    (fun T hT => (hN T (haN.trans (le_of_lt hT))).2.1)
    (heS.mono_set fun T hT => hb T (hab.trans (le_of_lt hT))) hZm (fun T _ => hZ0 T)
    (fun T hT => (hN T (haN.trans (le_of_lt hT))).2.2)
  -- the bounded piece `(4, a]`
  have hI4 : IntegrableOn (fun T => Z T / T ^ 2) (Ioc 4 a) := by
    refine Measure.integrableOn_of_bounded (M := Z a / 16) measure_Ioc_lt_top.ne
      (hZm.div (measurable_id.pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with T hT
    have hT0 : 0 < T := by linarith [hT.1]
    have hZT : Z T ≤ Z a := integral_mono (hint T hT0) (hint a (by linarith))
      (slice_le hp0 hf0 hT0 hT.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hZ0 T) (sq_nonneg T))]
    have h16 : (16 : ℝ) ≤ T ^ 2 := by nlinarith [hT.1]
    calc Z T / T ^ 2 ≤ Z a / T ^ 2 := by gcongr
      _ ≤ Z a / 16 := div_le_div_of_nonneg_left (hZ0 a) (by norm_num) h16
  have hscale : IntegrableOn (fun T => Z T / T ^ 2) (Ioi 4) := by
    rw [← Ioc_union_Ioi_eq_Ioi ha4]
    exact hI4.union hIa
  have hw : Integrable (fun x => p x / (1 + f x)) μ :=
    integrable_div_one_add_of_scale hp hf hp0 hf0
      ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun T (hT : 4 < T) => hint T (by linarith))) hscale
  exact ⟨hL, hw, (RicciFlow.Geometry.QuadraticDensity.gaussian_loss_sublinear μ f p
    hf.aemeasurable (Eventually.of_forall hf0) hw).2⟩

end RicciFlow.Analysis
