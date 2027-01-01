/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.CDF
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Canonical Gaussian quantile on the exact CDF range

Inverse laws, interior derivative and continuity, and one-sided infinite
limits at the probability endpoints. No inverse law is asserted outside (0,1).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

/-- The canonical inverse of the actual Gaussian CDF; laws are restricted to its range. -/
def gaussianQuantile (m : ℝ) (v : ℝ≥0) : ℝ → ℝ :=
  Function.invFun (cdf (gaussianReal m v))

/-- The inverse recovers each original finite Gaussian coordinate. -/
theorem gaussianQuantile_cdf (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianQuantile m v (cdf (gaussianReal m v) x) = x :=
  Function.leftInverse_invFun (strictMono_cdf_gaussianReal m hv).injective x

/-- The CDF recovers every probability strictly between zero and one. -/
theorem cdf_gaussianQuantile (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) : cdf (gaussianReal m v) (gaussianQuantile m v a) = a := by
  apply Function.invFun_eq
  have hx : a ∈ Set.range (cdf (gaussianReal m v)) := by
    rw [range_cdf_gaussianReal m hv]
    exact ha
  exact hx

/-- Actual Gaussian quantiles are continuous at every interior probability. -/
theorem continuousAt_gaussianQuantile (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) : ContinuousAt (gaussianQuantile m v) a := by
  apply tendsto_order.mpr
  have hm := strictMono_cdf_gaussianReal m hv
  constructor
  · intro b hb
    have hba : cdf (gaussianReal m v) b < a := by
      rw [← cdf_gaussianQuantile m hv ha]
      exact hm hb
    filter_upwards [Ioo_mem_nhds ha.1 ha.2,Ioi_mem_nhds hba] with u hu hbu
    apply hm.lt_iff_lt.mp
    simpa only [cdf_gaussianQuantile m hv hu,mem_Ioi] using hbu
  · intro b hb
    have hab : a < cdf (gaussianReal m v) b := by
      rw [← cdf_gaussianQuantile m hv ha]
      exact hm hb
    filter_upwards [Ioo_mem_nhds ha.1 ha.2,Iio_mem_nhds hab] with u hu hub
    apply hm.lt_iff_lt.mp
    simpa only [cdf_gaussianQuantile m hv hu,mem_Iio] using hub

/-- Inverse-CDF derivative with the actual strictly positive Gaussian density. -/
theorem hasDerivAt_gaussianQuantile (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (gaussianQuantile m v) (gaussianPDFReal m v (gaussianQuantile m v a))⁻¹ a := by
  apply HasDerivAt.of_local_left_inverse (continuousAt_gaussianQuantile m hv ha)
    (hasDerivAt_cdf_gaussianReal m hv _) (gaussianPDFReal_pos m v _ hv).ne'
  filter_upwards [Ioo_mem_nhds ha.1 ha.2] with u hu
  exact cdf_gaussianQuantile m hv hu

/-- Symmetry of the actual centered quantile. -/
theorem gaussianQuantile_zero_one_sub {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) : gaussianQuantile 0 v (1-a) = -gaussianQuantile 0 v a := by
  apply (strictMono_cdf_gaussianReal 0 hv).injective
  rw [cdf_gaussianReal_zero_neg hv,cdf_gaussianQuantile 0 hv ha,
    cdf_gaussianQuantile 0 hv (show 1-a ∈ Ioo (0 : ℝ) 1 from
      ⟨by linarith [ha.2],by linarith [ha.1]⟩)]

/-- The true quantile escapes to negative infinity at the left probability endpoint. -/
theorem tendsto_gaussianQuantile_zero (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianQuantile m v) (𝓝[>] (0 : ℝ)) atBot := by
  apply tendsto_atBot.mpr
  intro b
  have hb := (cdf_gaussianReal_mem_Ioo m hv b).1
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with a ha hab
  apply (strictMono_cdf_gaussianReal m hv).le_iff_le.mp
  rw [cdf_gaussianQuantile m hv ha]
  exact le_of_lt hab

/-- The true quantile escapes to positive infinity at the right probability endpoint. -/
theorem tendsto_gaussianQuantile_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianQuantile m v) (𝓝[<] (1 : ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hb := (cdf_gaussianReal_mem_Ioo m hv b).2
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb)] with a ha hab
  apply (strictMono_cdf_gaussianReal m hv).le_iff_le.mp
  rw [cdf_gaussianQuantile m hv ha]
  exact le_of_lt hab

end ProbabilityTheory
