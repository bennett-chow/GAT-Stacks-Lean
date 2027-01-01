/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Strong scalar multiplier estimates on varying measured spaces. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace MeasureTheory.Lp

/-- Uniformly bounded multipliers preserve vanishing strong L2 differences
on varying spaces and measures; all products are actual AE representatives. -/
theorem tendsto_norm_mul_sub_zero
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (u v w z : ∀ i, Lp ℝ 2 (μ i))
    (a : ∀ i, X i → ℝ) {C : ℝ}
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ i, |a i x| ≤ C)
    (hw : ∀ i, w i =ᵐ[μ i] fun x => a i x * u i x)
    (hz : ∀ i, z i =ᵐ[μ i] fun x => a i x * v i x)
    (hlim : Tendsto (fun i => ‖u i - v i‖) l (𝓝 0)) :
    Tendsto (fun i => ‖w i - z i‖) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_
    (by simpa only [mul_zero] using hlim.const_mul C)
  filter_upwards [hbound] with i hi
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (w i) (z i), Lp.coeFn_sub (u i) (v i), hw i, hz i, hi]
      with x h1 h2 h3 h4 h5
  simp only [h1, h2, Pi.sub_apply, h3, h4, ← mul_sub, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)

/-- AE uniform scalar approximation implies strong L2 approximation on
varying probability spaces. No common source domain is required. -/
theorem tendsto_norm_sub_zero_of_uniform_ae
    {ι : Type*} {l : Filter ι} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbabilityMeasure (X i)) (u v : ∀ i, Lp ℝ 2 (μ i : Measure (X i)))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᵐ x ∂(μ i : Measure (X i)),
      |u i x - v i x| < ε) :
    Tendsto (fun i => ‖u i - v i‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hclose (ε / 2) (by positivity)] with i hi
  have hb : ‖u i - v i‖ ≤ ε / 2 := by
    have hh := Lp.norm_le_of_ae_bound (f := u i - v i)
      (show 0 ≤ ε / 2 by positivity) (by
        filter_upwards [Lp.coeFn_sub (u i) (v i), hi] with x hx hh
        simpa only [hx, Pi.sub_apply, Real.norm_eq_abs] using hh.le)
    simpa only [measureUnivNNReal, measure_univ, ENNReal.toNNReal_one, NNReal.coe_one,
      Real.one_rpow, one_mul] using hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact hb.trans_lt (by linarith)
end MeasureTheory.Lp
