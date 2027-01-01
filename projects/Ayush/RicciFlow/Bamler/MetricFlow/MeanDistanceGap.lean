/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeanDistance
import RicciFlow.MeasureTheory.MetricMeanDistance.Variance
import RicciFlow.MeasureTheory.Integral.RootMoment
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
/-! # Mean-distance variance gaps for concentrated metric flows
The upper estimate in journal Lemma 4.2 is proved from the concentration law,
Lemma 2.8, reproduction, and the square-root moment inequality.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Concentration makes every pair of backward kernel rows have finite cross variance. -/
theorem kernel_variance_ne_top (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    metricVariance (F.kernel s t hst x) (F.kernel s t hst y) ≠ ∞ :=
  ne_top_of_le_ne_top (by finiteness) (hF s t hst x y)
/-- The real form of the concentration estimate for two kernel rows. -/
theorem kernel_variance_toReal_le (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    (metricVariance (F.kernel s t hst x) (F.kernel s t hst y)).toReal ≤
      dist x y ^ 2 + (H : ℝ) * ((t : ℝ) - s) := by
  have h := ENNReal.toReal_mono (by finiteness) (hF s t hst x y)
  have hc : 0 ≤ (H : ℝ) * ((t : ℝ) - s) := mul_nonneg H.coe_nonneg (sub_nonneg.mpr hst)
  rw [ENNReal.toReal_add (ENNReal.pow_ne_top (edist_ne_top x y)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_ofReal hc] at h
  exact h
/-- The kernel variance root is bounded by its independent mean plus two concentration errors. -/
theorem sqrt_kernel_variance_le_mean_add (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    metricVariance (F.kernel s t hst x) (F.kernel s t hst y) ^ (1 / (2 : ℝ)) ≤
      metricMeanDistance (F.kernel s t hst x) (F.kernel s t hst y) +
        2 * ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) := by
  have hx := hF s t hst x x
  have hy := hF s t hst y y
  simp only [edist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add] at hx hy
  have h := sqrt_variance_le_metricMeanDistance_add
    (F.kernelProbability s t hst x) (F.kernelProbability s t hst y)
  have hbound : metricMeanDistance (F.kernel s t hst x) (F.kernel s t hst y) +
      metricVariance (F.kernel s t hst x) (F.kernel s t hst x) ^ (1 / (2 : ℝ)) +
      metricVariance (F.kernel s t hst y) (F.kernel s t hst y) ^ (1 / (2 : ℝ)) ≤
      metricMeanDistance (F.kernel s t hst x) (F.kernel s t hst y) +
        2 * ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) := by
    rw [two_mul, ← add_assoc]
    exact add_le_add (add_le_add le_rfl (ENNReal.rpow_le_rpow hx (by positivity)))
      (ENNReal.rpow_le_rpow hy (by positivity))
  exact h.trans hbound
/-- Pointwise variance-gap estimate underlying journal Lemma 4.2. -/
theorem edist_le_kernel_mean_add_sqrt_gap (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    edist x y ≤ metricMeanDistance (F.kernel s t hst x) (F.kernel s t hst y) +
      ENNReal.ofReal (dist x y ^ 2 -
        (metricVariance (F.kernel s t hst x) (F.kernel s t hst y)).toReal +
        (H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) +
      2 * ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) := by
  let v := metricVariance (F.kernel s t hst x) (F.kernel s t hst y)
  let C := (H : ℝ) * ((t : ℝ) - s)
  have hC : 0 ≤ C := mul_nonneg H.coe_nonneg (sub_nonneg.mpr hst)
  have hv : v ≠ ∞ := F.kernel_variance_ne_top hF s t hst x y
  have hq : 0 ≤ dist x y ^ 2 - v.toReal + C := by
    have := F.kernel_variance_toReal_le hF s t hst x y
    change v.toReal ≤ dist x y ^ 2 + C at this
    linarith
  have hd : dist x y ≤ Real.sqrt v.toReal + Real.sqrt (dist x y ^ 2 - v.toReal + C) := by
    have hv2 := Real.sq_sqrt (show 0 ≤ v.toReal from ENNReal.toReal_nonneg)
    have hq2 := Real.sq_sqrt hq
    nlinarith [Real.sqrt_nonneg v.toReal, Real.sqrt_nonneg (dist x y ^ 2 - v.toReal + C),
      dist_nonneg (x := x) (y := y),
      mul_nonneg (Real.sqrt_nonneg v.toReal)
        (Real.sqrt_nonneg (dist x y ^ 2 - v.toReal + C))]
  have he : edist x y ≤ v ^ (1 / (2 : ℝ)) +
      ENNReal.ofReal (dist x y ^ 2 - v.toReal + C) ^ (1 / (2 : ℝ)) := by
    have hvroot : v ^ (1 / (2 : ℝ)) = ENNReal.ofReal (Real.sqrt v.toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hv]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        ← Real.sqrt_eq_rpow]
    rw [hvroot, ENNReal.ofReal_rpow_of_nonneg hq (by positivity),
      ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), edist_dist]
    exact ENNReal.ofReal_le_ofReal hd
  have hr := F.sqrt_kernel_variance_le_mean_add hF s t hst x y
  calc
    _ ≤ v ^ (1 / (2 : ℝ)) +
        ENNReal.ofReal (dist x y ^ 2 - v.toReal + C) ^ (1 / (2 : ℝ)) := he
    _ ≤ (metricMeanDistance (F.kernel s t hst x) (F.kernel s t hst y) +
        2 * ENNReal.ofReal C ^ (1 / (2 : ℝ))) +
        ENNReal.ofReal (dist x y ^ 2 - v.toReal + C) ^ (1 / (2 : ℝ)) :=
      add_le_add hr le_rfl
    _ = _ := by dsimp [v, C]; ac_rfl

theorem ConjugateHeatFlow.metricMeanDistance_reverse_le_variance_gap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t) ≠ ∞) :
    metricMeanDistance (μ.probability t : Measure (F.Slice t)) (ν.probability t) ≤
      metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s) +
      ENNReal.ofReal ((metricVariance (μ.probability t : Measure (F.Slice t))
        (ν.probability t)).toReal -
        (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal +
        (H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) +
      2 * ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ^ (1 / (2 : ℝ)) := by
  let R := (μ.probability t : Measure (F.Slice t)).prod
    (ν.probability t : Measure (F.Slice t))
  let v (p : F.Slice t × F.Slice t) :=
    metricVariance (F.kernel s t hst p.1) (F.kernel s t hst p.2)
  let m (p : F.Slice t × F.Slice t) :=
    metricMeanDistance (F.kernel s t hst p.1) (F.kernel s t hst p.2)
  let C := (H : ℝ) * ((t : ℝ) - s)
  let Q (p : F.Slice t × F.Slice t) :=
    ENNReal.ofReal (dist p.1 p.2 ^ 2 - (v p).toReal + C)
  have hV : (∫⁻ p, v p ∂R) =
      metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s) := by
    rw [μ.reproduction s t hst, ν.reproduction s t hst, metricVariance_comp_kernel]
    exact lintegral_prod _ (measurable_metricVariance_kernel _ _).aemeasurable
  have hM : (∫⁻ p, m p ∂R) =
      metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s) := by
    rw [μ.reproduction s t hst, ν.reproduction s t hst, metricMeanDistance_comp_kernel]
    exact lintegral_prod _ (measurable_metricMeanDistance_kernel _ _).aemeasurable
  have hD : (∫⁻ p : F.Slice t × F.Slice t, edist p.1 p.2 ^ 2 ∂R) =
      metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t) :=
    lintegral_prod _ (measurable_edist.pow_const 2).aemeasurable
  have hvs : metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩)
      (F.variance_le hF μ ν s t hst)
  have hm : Measurable m := measurable_metricMeanDistance_kernel _ _
  have hv : Measurable v := measurable_metricVariance_kernel _ _
  have hQ : Measurable Q := by fun_prop
  have hQint : (∫⁻ p, Q p ∂R) =
      ENNReal.ofReal ((metricVariance (μ.probability t : Measure (F.Slice t))
        (ν.probability t)).toReal -
        (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal + C) := by
    have h := lintegral_ofReal_sub_toReal_add_const R
      (measurable_edist.pow_const 2) hv (by rw [hD]; exact hfin)
      (by rw [hV]; exact hvs) C (Eventually.of_forall fun p => ?_)
    · rw [hD, hV] at h
      simpa only [Q, ENNReal.toReal_pow, edist_dist,
        ENNReal.toReal_ofReal dist_nonneg] using h
    · rw [ENNReal.toReal_pow, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      have h := F.kernel_variance_toReal_le hF s t hst p.1 p.2
      change (v p).toReal ≤ dist p.1 p.2 ^ 2 + C at h
      linarith
  calc
    _ = ∫⁻ p : F.Slice t × F.Slice t, edist p.1 p.2 ∂R :=
      metricMeanDistance_eq_lintegral_prod _ _
    _ ≤ ∫⁻ p, m p + Q p ^ (1 / (2 : ℝ)) +
        2 * ENNReal.ofReal C ^ (1 / (2 : ℝ)) ∂R :=
      lintegral_mono (fun p => F.edist_le_kernel_mean_add_sqrt_gap hF s t hst p.1 p.2)
    _ = (∫⁻ p, m p ∂R) + (∫⁻ p, Q p ^ (1 / (2 : ℝ)) ∂R) +
        2 * ENNReal.ofReal C ^ (1 / (2 : ℝ)) := by
      rw [lintegral_add_left (f := fun p => m p + Q p ^ (1 / (2 : ℝ)))
        (hm.add (hQ.pow_const _)), lintegral_add_left hm]
      simp [R]
    _ ≤ (∫⁻ p, m p ∂R) + (∫⁻ p, Q p ∂R) ^ (1 / (2 : ℝ)) +
        2 * ENNReal.ofReal C ^ (1 / (2 : ℝ)) :=
      add_le_add (add_le_add le_rfl
        (lintegral_rpow_half_le_rpow_half_lintegral R hQ.aemeasurable)) le_rfl
    _ = _ := by rw [hM, hQint]

theorem ConjugateHeatFlow.variance_gap_nonneg
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t) ≠ ∞) :
    0 ≤ (metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal -
      (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal +
      (H : ℝ) * ((t : ℝ) - s) := by
  have hC : 0 ≤ (H : ℝ) * ((t : ℝ) - s) := mul_nonneg H.coe_nonneg (sub_nonneg.mpr hst)
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) (F.variance_le hF μ ν s t hst)
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hC] at h
  linarith

theorem ConjugateHeatFlow.metricMeanDistance_sub_le_sqrt_variance_gap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricVariance (μ.probability t : Measure (F.Slice t)) (ν.probability t) ≠ ∞) :
    (metricMeanDistance (μ.probability t : Measure (F.Slice t)) (ν.probability t)).toReal -
      (metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal ≤
      Real.sqrt ((metricVariance (μ.probability t : Measure (F.Slice t))
        (ν.probability t)).toReal -
        (metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s)).toReal +
        (H : ℝ) * ((t : ℝ) - s)) +
      2 * Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) := by
  have hvs : metricVariance (μ.probability s : Measure (F.Slice s)) (ν.probability s) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩)
      (F.variance_le hF μ ν s t hst)
  have hms := metricMeanDistance_ne_top_of_metricVariance_ne_top
    (μ.probability s : Measure (F.Slice s)) (ν.probability s) hvs
  have hC : 0 ≤ (H : ℝ) * ((t : ℝ) - s) := mul_nonneg H.coe_nonneg (sub_nonneg.mpr hst)
  have hG := μ.variance_gap_nonneg F hF ν s t hst hfin
  have h := ENNReal.toReal_mono (by finiteness)
    (μ.metricMeanDistance_reverse_le_variance_gap F hF ν s t hst hfin)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add hms (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hG,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  linarith

end Bamler.MetricFlow
