/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
import RicciFlow.MeasureTheory.MetricVariance.Kernel
import Mathlib.Tactic.Linarith

/-!
# Variance propagation for concentrated metric flows
-/

open MeasureTheory ProbabilityTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Independent-pair kernel variance is bounded by squared terminal distance plus
H times the elapsed backward time. -/
def IsHConcentrated (F : MetricFlow.{u} I) (H : NNReal) : Prop :=
  ∀ (s t : I) (hst : s ≤ t) (x y : F.Slice t),
    metricVariance (F.kernel s t hst x) (F.kernel s t hst y) ≤
      edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ)))
/-- Two conjugate heat flows on an H-concentrated metric flow obey variance
propagation, including infinite moments: journal Proposition 3.23. -/
theorem variance_le (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t) :
    metricVariance (μ.probability s : Measure (F.Slice s))
      (ν.probability s : Measure (F.Slice s)) ≤
    metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t : Measure (F.Slice t)) +
      ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
  rw [μ.reproduction s t hst, ν.reproduction s t hst]
  exact metricVariance_comp_kernel_le _ _ _ _ (hF s t hst)
/-- For finite variances, variance plus H times the current time is nondecreasing.
This records the corrected sign in the kernel-specialization display of the source. -/
theorem variance_add_time_monotone (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) (μ ν : F.ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t : Measure (F.Slice t)) ≠ ∞) :
    Monotone (fun t : I => (metricVariance (μ.probability t : Measure (F.Slice t))
      (ν.probability t : Measure (F.Slice t))).toReal + (H : ℝ)*(t : ℝ)) := by
  intro s t hst
  have hc : 0 ≤ (H : ℝ)*((t : ℝ)-(s : ℝ)) :=
    mul_nonneg H.property (sub_nonneg.mpr hst)
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hfin t, ENNReal.ofReal_ne_top⟩)
    (variance_le F hF μ ν s t hst)
  rw [ENNReal.toReal_add (hfin t) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc] at h
  linarith
/-- Concentration is preserved by restriction to any subset of times. -/
theorem IsHConcentrated.restrict (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) {J : Set ℝ} (hJI : J ⊆ I) :
    (F.restrict hJI).IsHConcentrated H := by
  intro s t hst x y
  exact hF ⟨s,hJI s.property⟩ ⟨t,hJI t.property⟩ hst x y
/-- For two fixed terminal points, backward kernel variance plus H times the
slice time is nondecreasing. Kernel variances are finite by concentration. -/
theorem kernel_variance_add_time_monotone (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) (t : I) (x y : F.Slice t) :
    Monotone (fun s : ↥(I ∩ Iic (t : ℝ)) =>
      (metricVariance (F.kernel ⟨s,s.property.1⟩ t s.property.2 x)
        (F.kernel ⟨s,s.property.1⟩ t s.property.2 y)).toReal + (H : ℝ)*(s : ℝ)) := by
  apply variance_add_time_monotone
    (F.restrict (show I ∩ Iic (t : ℝ) ⊆ I from inter_subset_left))
    (hF.restrict F inter_subset_left) (F.conjugateHeatKernel t x) (F.conjugateHeatKernel t y)
  intro s
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (edist_ne_top x y), ENNReal.ofReal_ne_top⟩)
    (hF ⟨s,s.property.1⟩ t s.property.2 x y)
/-- The one-point flow is H-concentrated for every nonnegative H. -/
theorem onePoint_isHConcentrated (I : Set ℝ) (H : NNReal) :
    (onePoint I).IsHConcentrated H := by
  intro s t hst x y
  change metricVariance (Measure.dirac x) (Measure.dirac y) ≤ _
  rw [metricVariance_dirac_dirac]
  have hxy : x = y := Subsingleton.elim (α := PUnit.{1}) _ _
  rw [hxy]
  simp
end Bamler.MetricFlow
