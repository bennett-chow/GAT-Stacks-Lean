/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantile comparison for heat kernels

Integrating an error against a Markov kernel and transferring it through
a coupling of the marked probabilities. The geometric input for the error
and the existence of the coupling come from the written proofs.
-/

namespace RicciFlow.Bamler

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- A window longer than the exceptional set contains a comparison time. -/
-- BEGIN READER gaussian_good_window
theorem gaussian_good_window (E : Set ℝ) (a b r : ℝ)
    (hE : volume E ≤ ENNReal.ofReal (r ^ 2)) (hw : r ^ 2 < b - a) :
    ∃ t ∈ Ioo a b, t ∉ E := by
  by_contra! h
  have hsub : Ioo a b ⊆ E := fun t ht => h t ht
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hE)
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (le_trans (sq_nonneg _) hw.le),
    ENNReal.toReal_ofReal (sq_nonneg r)] at hle
  exact hw.not_ge hle
-- END READER gaussian_good_window

/-- Pay only the first moment of the distance between two independent samples. -/
-- BEGIN READER gaussian_mean_from_spread
theorem gaussian_mean_from_spread {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (d : Y → ℝ) (hd : Integrable d ν)
    (hd₂ : Integrable (fun y => d y ^ 2) ν) (H : ℝ)
    (h : (∫ y, d y ^ 2 ∂ν) ≤ H) :
    (∫ y, d y ∂ν) ≤ Real.sqrt H := by
  let m := ∫ y, d y ∂ν
  have h₂ : m ^ 2 ≤ H := by
    have hi := (hd.const_mul (2 * m)).sub (integrable_const (μ := ν) (m ^ 2))
    have hle := integral_mono hi hd₂ (fun y => show 2 * m * d y - m ^ 2 ≤ d y ^ 2 by
      nlinarith [sq_nonneg (m - d y)])
    change (∫ y, 2 * m * d y - m ^ 2 ∂ν) ≤ ∫ y, d y ^ 2 ∂ν at hle
    rw [integral_sub (hd.const_mul _) (integrable_const _), integral_const_mul] at hle
    simp only [integral_const, probReal_univ, one_smul] at hle
    change 2 * m * m - m ^ 2 ≤ _ at hle
    linarith
  exact le_trans (le_abs_self m) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h₂)
-- END READER gaussian_mean_from_spread

/-- Localize the coupling estimate at a point using a positive-mass set in its slice. -/
-- BEGIN READER gaussian_mark_transfer
theorem gaussian_mark_transfer {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
    (S : Set X) (hS : MeasurableSet S) (hm : 0 < μ.real S)
    (π : Measure (Y × Z)) (hπ : π.map Prod.fst = K ∘ₘ μ)
    (e : Y → ℝ) (he : Integrable e (K ∘ₘ μ)) (he₀ : ∀ y, 0 ≤ e y)
    (cost : Y × Z → ℝ) (hc : Integrable cost π) (hec : ∀ z, e z.1 ≤ cost z)
    (D R A B r : ℝ) (hcost : (∫ z, cost z ∂π) ≤ r)
    (hloc : ∀ x ∈ S, D ≤ R + A + B + ∫ y, e y ∂K x) :
    D ≤ R + A + B + r / μ.real S := by
  have hmap : Integrable e (π.map Prod.fst) := hπ.symm ▸ he
  have hcoup : (∫ y, e y ∂(K ∘ₘ μ)) ≤ r := by
    rw [← hπ, integral_map measurable_fst.aemeasurable hmap.aestronglyMeasurable]
    exact (integral_mono (hmap.comp_measurable measurable_fst) hc hec).trans hcost
  rw [Measure.comp_eq_comp_const_apply] at he hcoup
  rw [Kernel.integral_comp he] at hcoup
  have hi : Integrable (fun x => ∫ y, e y ∂K x) μ := he.integral_comp
  rw [Kernel.const_apply] at hcoup
  have hm₁ : μ.real S * (D - (R + A + B)) ≤ r := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply le_trans _ ((setIntegral_le_integral (s := S) hi
      (Filter.Eventually.of_forall fun x => integral_nonneg he₀)).trans hcoup)
    apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hS
    exact fun x hx => sub_le_iff_le_add'.mpr (hloc x hx)
  rw [← sub_le_iff_le_add', le_div_iff₀ hm, mul_comm]
  exact hm₁
-- END READER gaussian_mark_transfer


/-- Transfer the conditional comparison at two interior times. Here K takes
the source to the first good time, D is the error at the chosen source, B is
the target time error, and e bounds the residual error at the first good time. -/
-- BEGIN READER gaussian_transfer_at_good_times
theorem gaussian_transfer_at_good_times {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MetricSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X Y) [IsMarkovKernel K]
    (S : Set X) (hS : MeasurableSet S) (hm : 0 < μ.real S)
    (π : Measure (Y × Z)) (hπ : π.map Prod.fst = K ∘ₘ μ)
    (e : Y → ℝ) (he : Integrable e (K ∘ₘ μ)) (he₀ : ∀ y, 0 ≤ e y)
    (cost : Y × Z → ℝ) (hc : Integrable cost π) (hec : ∀ z, e z.1 ≤ cost z)
    (D R H B r : ℝ) (hcost : (∫ z, cost z ∂π) ≤ r)
    (hd : ∀ x ∈ S, Integrable (fun z : Y × Y => dist z.1 z.2) ((K x).prod (K x)))
    (hd₂ : ∀ x ∈ S, Integrable (fun z : Y × Y => dist z.1 z.2 ^ 2) ((K x).prod (K x)))
    (hH : ∀ x ∈ S, (∫ z : Y × Y, dist z.1 z.2 ^ 2 ∂(K x).prod (K x)) ≤ H)
    (hei : ∀ x ∈ S, Integrable e (K x))
    (hloc : ∀ x ∈ S, ∀ y, D ≤ R + (∫ v, dist y v ∂K x) + B + e y) :
    D ≤ R + Real.sqrt H + B + r / μ.real S := by
  apply gaussian_mark_transfer μ K S hS hm π hπ e he he₀ cost hc hec D R _ B r hcost
  intro x hx
  have hmean := gaussian_mean_from_spread _ _ (hd x hx) (hd₂ x hx) H (hH x hx)
  rw [integral_prod _ (hd x hx)] at hmean
  have hdist : Integrable (fun y => ∫ v, dist y v ∂K x) (K x) :=
    (hd x hx).integral_prod_left
  have hsum : (∫ _ : Y, D - R - B ∂K x) ≤
      ∫ y, (∫ v, dist y v ∂K x) + e y ∂K x := by
    apply integral_mono (integrable_const _) (hdist.add (hei x hx))
    intro y
    change D - R - B ≤ (∫ v, dist y v ∂K x) + e y
    linarith [hloc x hx y]
  rw [integral_const, probReal_univ, one_smul, integral_add hdist (hei x hx)] at hsum
  linarith
-- END READER gaussian_transfer_at_good_times


/-- Enlarge a sublevel set to compare two different vertical parameters.
The two inequalities defining a quantile are hypotheses. -/
-- BEGIN READER gaussian_fibre_quantile_upper
theorem gaussian_fibre_quantile_upper {X V : Type*} [MetricSpace X]
    [MeasurableSpace X] [MetricSpace V] (μ : Measure X) [IsProbabilityMeasure μ]
    (Φ : ℝ → ℝ) (hΦ : Monotone Φ) (σ : ℝ)
    (henlarge : ∀ (S : Set X), MeasurableSet S → ∀ t t' : ℝ, t < t' →
      Φ t ≤ μ.real S → Φ t' ≤ μ.real {y | ∃ x ∈ S, dist x y < σ * (t' - t)})
    (F : X → V → ℝ) (hf : ∀ v, Measurable (fun x => F x v))
    (hlip : ∀ x y v u, F y u - F x v ≤ Real.sqrt (dist x y ^ 2 + dist v u ^ 2))
    (w : ℝ → V → ℝ) (hw : ∀ t v, Φ t ≤ μ.real {x | F x v ≤ w t v})
    (hmin : ∀ t v b, Φ t ≤ μ.real {x | F x v ≤ b} → w t v ≤ b)
    (t t' : ℝ) (v u : V) :
    w t' u - w t v ≤ Real.sqrt ((σ * (t' - t)) ^ 2 + dist v u ^ 2) := by
  rw [sub_le_iff_le_add]
  apply hmin
  let S := {x | F x v ≤ w t v}
  have hkey : ∀ x y, x ∈ S → dist x y ^ 2 ≤ (σ * (t' - t)) ^ 2 →
      F y u ≤ Real.sqrt ((σ * (t' - t)) ^ 2 + dist v u ^ 2) + w t v := by
    intro x y hx hxy
    have h := (hlip x y v u).trans (Real.sqrt_le_sqrt (add_le_add_left hxy _))
    exact (sub_le_iff_le_add.mp h).trans (add_le_add_right hx _)
  rcases lt_or_ge t t' with h | h
  · have hs : MeasurableSet S := measurableSet_le (hf v) measurable_const
    apply (henlarge S hs t t' h (hw t v)).trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro y ⟨x, hx, hxy⟩
    exact hkey x y hx (pow_le_pow_left₀ dist_nonneg hxy.le 2)
  · apply ((hΦ h).trans (hw t v)).trans
    refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun y hy => hkey y y hy (by rw [dist_self, zero_pow (by decide)]; exact sq_nonneg _)
-- END READER gaussian_fibre_quantile_upper


/-- The greatest vertical increment in a product ball with a prescribed
local upper slope. No length-space hypothesis enters. -/
-- BEGIN READER gaussian_subgraph_height
theorem gaussian_subgraph_height (d h r L b : ℝ) (hr : 0 ≤ r)
    (hball : d ^ 2 + h ^ 2 ≤ r ^ 2) (hslope : b ≤ L * d + h) :
    b ≤ r * Real.sqrt (1 + L ^ 2) := by
  apply hslope.trans
  have hsq : (L * d + h) ^ 2 ≤ (r * Real.sqrt (1 + L ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (L * h - d),
      mul_le_mul_of_nonneg_right hball (show 0 ≤ 1 + L ^ 2 by positivity)]
  nlinarith [mul_nonneg hr (Real.sqrt_nonneg (1 + L ^ 2))]
-- END READER gaussian_subgraph_height

/-- A Lipschitz image of a symmetric law is separated from any expansion
by more than its Lipschitz constant. Use the test measuring distance to w(0). -/
-- BEGIN READER gaussian_clock_test
theorem gaussian_clock_test (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (w : ℝ → ℝ) (σ A : ℝ) (hA : 0 ≤ A) (hw : ∀ x, |w x - w 0| ≤ σ * |x|)
    (hx : Integrable (fun x : ℝ => |x|) γ)
    (hw₁ : Integrable (fun x => |w x - w 0|) γ)
    (h₁ : Integrable (fun x => |A * x - w 0|) γ)
    (h₂ : Integrable (fun x => |A * x + w 0|) γ)
    (hsymm : (∫ x, |A * x - w 0| ∂γ) = ∫ x, |A * x + w 0| ∂γ) :
    (A - σ) * (∫ x, |x| ∂γ) ≤
      (∫ x, |A * x - w 0| ∂γ) - ∫ x, |w x - w 0| ∂γ := by
  have hw₂ := integral_mono hw₁ (hx.const_mul σ) hw
  rw [integral_const_mul] at hw₂
  have h : (∫ x, 2 * A * |x| ∂γ) ≤
      ∫ x, |A * x - w 0| + |A * x + w 0| ∂γ := by
    apply integral_mono (hx.const_mul _) (h₁.add h₂)
    intro x
    calc
      2 * A * |x| = |(A * x - w 0) + (A * x + w 0)| := by
        rw [show A * x - w 0 + (A * x + w 0) = 2 * A * x by ring,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * A)]
      _ ≤ _ := abs_add_le _ _
  rw [integral_const_mul, integral_add h₁ h₂, ← hsymm] at h
  linarith
-- END READER gaussian_clock_test

end RicciFlow.Bamler
