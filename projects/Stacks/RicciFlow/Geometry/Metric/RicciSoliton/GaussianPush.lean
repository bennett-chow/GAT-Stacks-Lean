/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Pushing a Gaussian measure to the unit interval

Let `(X, μ)` be a measure space with measurable `f ≥ 0` and `H ≥ 0`, and fix `T > 0`. The
measure `ν_T` is the pushforward of `T⁻¹ H e^{-f/T} dμ` by `x = e^{-f/T}`. Since `f ≥ 0` it
lives on `(0, 1]`.

* Multiplication by `xⁿ` changes the scale from `T` to `T/(n+1)`:
  `∫_{[0,1]} xⁿ dν_T = T⁻¹ ∫ H e^{-f/(T/(n+1))} dμ = Z_H(T/(n+1))/T`.
* The sublevel `f ≤ T` is `x ≥ e⁻¹`, and division by `x` undoes the Gaussian factor:
  `∫_{[e⁻¹,1]} x⁻¹ dν_T = T⁻¹ ∫_{f ≤ T} H dμ`. The strict sublevel `f < T` corresponds to
  `(e⁻¹, 1]`.

Both identities hold pointwise after the change of variables, so they need no
integrability. Integrability of `H e^{-f/T}` gives the finiteness of `ν_T` required by
`moment_tests` and `sublevel_ramps`.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open MeasureTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- The pushforward of `T⁻¹ H e^{-f/T} dμ` by `x ↦ e^{-f x/T}`. -/
noncomputable def gaussianPush (μ : Measure X) (f H : X → ℝ) (T : ℝ) : Measure ℝ :=
  (μ.withDensity fun x => ((H x * Real.exp (-f x / T) / T).toNNReal : ℝ≥0∞)).map
    fun x => Real.exp (-f x / T)

private lemma density_measurable {f H : X → ℝ} (hf : Measurable f) (hH : Measurable H)
    (T : ℝ) : Measurable fun x => (H x * Real.exp (-f x / T) / T).toNNReal :=
  ((hH.mul ((hf.neg.div_const T).exp)).div_const T).real_toNNReal

omit [MeasurableSpace X] in
private lemma density_coe {f H : X → ℝ} (hH0 : ∀ x, 0 ≤ H x) {T : ℝ}
    (hT : 0 < T) (x : X) :
    ((H x * Real.exp (-f x / T) / T).toNNReal : ℝ) = H x * Real.exp (-f x / T) / T :=
  Real.coe_toNNReal _ (div_nonneg (mul_nonneg (hH0 x) (Real.exp_pos _).le) hT.le)

/-- Change of variables for `gaussianPush`: a set integral against `ν_T` is the integral
of `T⁻¹ H e^{-f/T} · g(e^{-f/T})` over the preimage. -/
private lemma setIntegral_gaussianPush {μ : Measure X} {f H : X → ℝ} (hf : Measurable f)
    (hH : Measurable H) (hH0 : ∀ x, 0 ≤ H x) {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : Measurable g) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ y in s, g y ∂gaussianPush μ f H T =
      ∫ x in (fun x => Real.exp (-f x / T)) ⁻¹' s,
        H x * Real.exp (-f x / T) / T * g (Real.exp (-f x / T)) ∂μ := by
  have hφ : Measurable fun x => Real.exp (-f x / T) := (hf.neg.div_const T).exp
  rw [gaussianPush, setIntegral_map hs hg.aestronglyMeasurable hφ.aemeasurable,
    restrict_withDensity (hφ hs),
    integral_withDensity_eq_integral_smul (density_measurable hf hH T)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, density_coe hH0 hT x]

/-- The pushed measure is finite when `H e^{-f/T}` is integrable. -/
theorem gaussianPush_finite {μ : Measure X} {f H : X → ℝ} (hf : Measurable f) {T : ℝ}
    (hi : Integrable (fun x => H x * Real.exp (-f x / T)) μ) :
    IsFiniteMeasure (gaussianPush μ f H T) := by
  have hφ : Measurable fun x => Real.exp (-f x / T) := (hf.neg.div_const T).exp
  refine ⟨?_⟩
  rw [gaussianPush, Measure.map_apply hφ MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hi.div_const T).lintegral_lt_top

/-- Multiplication by `xⁿ` changes the scale from `T` to `T/(n+1)`. -/
theorem gaussianPush_moment {μ : Measure X} {f H : X → ℝ} (hf : Measurable f)
    (hH : Measurable H) (hf0 : ∀ x, 0 ≤ f x) (hH0 : ∀ x, 0 ≤ H x) {T : ℝ} (hT : 0 < T)
    (n : ℕ) :
    ∫ y in Icc (0 : ℝ) 1, y ^ n ∂gaussianPush μ f H T =
      (∫ x, H x * Real.exp (-f x / (T / (n + 1))) ∂μ) / T := by
  rw [setIntegral_gaussianPush hf hH hH0 hT ((continuous_pow n).measurable)
    measurableSet_Icc]
  have hpre : (fun x => Real.exp (-f x / T)) ⁻¹' Icc 0 1 = univ := by
    ext x
    simp only [mem_preimage, mem_Icc, mem_univ, iff_true, Real.exp_le_one_iff]
    exact ⟨(Real.exp_pos _).le, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf0 x)) hT.le⟩
  rw [hpre, Measure.restrict_univ, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  have he : -f x / (T / (n + 1)) = -f x / T + n * (-f x / T) := by
    field_simp
    ring
  rw [← Real.exp_nat_mul, he, Real.exp_add]
  ring

/-- The closed and strict sublevels of `f` at `T` correspond to `[e⁻¹,1]` and `(e⁻¹,1]`,
and division by `x` undoes the Gaussian factor. -/
theorem gaussianPush_sublevel {μ : Measure X} {f H : X → ℝ} (hf : Measurable f)
    (hH : Measurable H) (hf0 : ∀ x, 0 ≤ f x) (hH0 : ∀ x, 0 ≤ H x) {T : ℝ} (hT : 0 < T) :
    ∫ y in Icc (Real.exp (-1)) 1, y⁻¹ ∂gaussianPush μ f H T =
        (∫ x in {x | f x ≤ T}, H x ∂μ) / T ∧
      ∫ y in Ioc (Real.exp (-1)) 1, y⁻¹ ∂gaussianPush μ f H T =
        (∫ x in {x | f x < T}, H x ∂μ) / T := by
  have hle1 (x : X) : Real.exp (-f x / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hf0 x)) hT.le)
  have hiff (x : X) : Real.exp (-1) ≤ Real.exp (-f x / T) ↔ f x ≤ T := by
    rw [Real.exp_le_exp, le_div_iff₀ hT]
    constructor <;> intro h <;> linarith
  have hiff' (x : X) : Real.exp (-1) < Real.exp (-f x / T) ↔ f x < T := by
    rw [Real.exp_lt_exp, lt_div_iff₀ hT]
    constructor <;> intro h <;> linarith
  have hcancel (x : X) :
      H x * Real.exp (-f x / T) / T * (Real.exp (-f x / T))⁻¹ = H x / T := by
    have := (Real.exp_pos (-f x / T)).ne'
    field_simp
  constructor
  · rw [setIntegral_gaussianPush hf hH hH0 hT measurable_inv measurableSet_Icc,
      ← integral_div]
    have hpre : (fun x => Real.exp (-f x / T)) ⁻¹' Icc (Real.exp (-1)) 1 = {x | f x ≤ T} := by
      ext x
      simp only [mem_preimage, mem_Icc, mem_ofPred_eq, hiff x, hle1 x, and_true]
    rw [hpre]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hcancel x)
  · rw [setIntegral_gaussianPush hf hH hH0 hT measurable_inv measurableSet_Ioc,
      ← integral_div]
    have hpre : (fun x => Real.exp (-f x / T)) ⁻¹' Ioc (Real.exp (-1)) 1 = {x | f x < T} := by
      ext x
      simp only [mem_preimage, mem_Ioc, mem_ofPred_eq, hiff' x, hle1 x, and_true]
    rw [hpre]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hcancel x)

end RicciFlow.Geometry.QuadraticDensity
