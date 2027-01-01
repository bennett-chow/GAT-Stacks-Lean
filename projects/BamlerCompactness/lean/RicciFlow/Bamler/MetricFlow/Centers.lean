/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.Center
import RicciFlow.MeasureTheory.MetricVariance.Concentration
import RicciFlow.MeasureTheory.WassersteinOne.PrimalVariance
import Mathlib.MeasureTheory.Measure.Support

/-!
# H-centers and concentration of backward transition probabilities

This formalizes journal Definition 3.24 and Proposition 3.25. The open-ball
assertion of Lemma 3.26 needs a positive radius; the closed-ball version also
covers zero radius, where the transition probability is proved to be Dirac.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter Metric
open scoped ENNReal
universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A center of a backward transition probability with second moment at most H times elapsed
time. -/
def IsHCenter (F : MetricFlow.{u} I) (H : NNReal)
    (s t : I) (hst : s ≤ t) (x : F.Slice t) (z : F.Slice s) : Prop :=
  metricVariance (Measure.dirac z) (F.kernel s t hst x) ≤
    ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ)))
/-- Every terminal point has an H-center on each earlier slice of an H-concentrated flow. -/
theorem exists_isHCenter (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    ∃ z, F.IsHCenter H s t hst x z := by
  obtain ⟨z,hz⟩ := exists_metricVariance_dirac_le (F.kernel s t hst x)
  refine ⟨z,hz.trans ?_⟩
  simpa using hF s t hst x x
/-- Any two H-centers of the same terminal point are at distance at most twice the square
root of H times elapsed time. -/
theorem dist_le_of_isHCenter (F : MetricFlow.{u} I) {H : NNReal}
    (s t : I) (hst : s ≤ t) {x : F.Slice t} {z w : F.Slice s}
    (hz : F.IsHCenter H s t hst x z) (hw : F.IsHCenter H s t hst x w) :
    dist z w ≤ 2 * Real.sqrt ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
  have hc : 0 ≤ (H : ℝ) * ((t : ℝ) - (s : ℝ)) :=
    mul_nonneg H.property (sub_nonneg.mpr hst)
  simpa only [two_mul] using dist_le_of_metricVariance_dirac_le (F.kernel s t hst x) hc hc hz hw
/-- The primal Wasserstein distance from an H-center to the transition probability is
bounded by the square root of H times elapsed time. -/
theorem wassersteinOnePrimal_le_of_isHCenter (F : MetricFlow.{u} I) {H : NNReal}
    (s t : I) (hst : s ≤ t) {x : F.Slice t} {z : F.Slice s}
    (hz : F.IsHCenter H s t hst x z) :
    wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
      (F.kernelProbability s t hst x) ≤
      ENNReal.ofReal (Real.sqrt ((H : ℝ) * ((t : ℝ) - (s : ℝ)))) := by
  have hc : 0 ≤ (H : ℝ) * ((t : ℝ) - (s : ℝ)) :=
    mul_nonneg H.property (sub_nonneg.mpr hst)
  have h := (wassersteinOnePrimal_le_metricVariance_rpow_half
    (Measure.dirac z).toProbabilityMeasure (F.kernelProbability s t hst x)).trans
      (ENNReal.rpow_le_rpow hz (by norm_num : 0 ≤ 1 / (2 : ℝ)))
  simpa only [ENNReal.ofReal_rpow_of_nonneg hc (by norm_num : 0 ≤ 1 / (2 : ℝ)),
    ← Real.sqrt_eq_rpow] using h
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- An H-center can be chosen in the support of the backward transition probability. -/
theorem exists_isHCenter_mem_support (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x : F.Slice t) :
    ∃ z ∈ (F.kernel s t hst x).support, F.IsHCenter H s t hst x z := by
  obtain ⟨z,hzs,hz⟩ := exists_mem_metricVariance_dirac_le (F.kernel s t hst x)
    (F.kernel s t hst x).measure_compl_support
  refine ⟨z,hzs,hz.trans ?_⟩
  simpa using hF s t hst x x
/-- The H-center open-ball bound, with the necessary positive-radius hypothesis made
explicit. -/
theorem one_sub_inv_le_kernel_ball_of_isHCenter (F : MetricFlow.{u} I) {H : NNReal}
    (s t : I) (hst : s ≤ t) {x : F.Slice t} {z : F.Slice s}
    (hz : F.IsHCenter H s t hst x z)
    (hpos : 0 < (H : ℝ) * ((t : ℝ) - (s : ℝ))) {A : ℝ} (hA : 0 < A) :
    1 - (ENNReal.ofReal A)⁻¹ ≤
      F.kernel s t hst x (ball z (Real.sqrt (A * ((H : ℝ) * ((t : ℝ) - (s : ℝ)))))) := by
  exact one_sub_inv_le_measure_ball_of_metricVariance_le _ _ hpos hA hz
/-- The H-center closed-ball bound, including zero elapsed time and zero concentration
constant. -/
theorem one_sub_inv_le_kernel_closedBall_of_isHCenter (F : MetricFlow.{u} I) {H : NNReal}
    (s t : I) (hst : s ≤ t) {x : F.Slice t} {z : F.Slice s}
    (hz : F.IsHCenter H s t hst x z) {A : ℝ} (hA : 0 < A) :
    1 - (ENNReal.ofReal A)⁻¹ ≤
      F.kernel s t hst x (closedBall z (Real.sqrt (A * ((H : ℝ) * ((t : ℝ) - (s : ℝ)))))) := by
  exact one_sub_inv_le_measure_closedBall_of_metricVariance_le _ _
    (mul_nonneg H.property (sub_nonneg.mpr hst)) hA hz
/-- At zero H times elapsed time, an H-center identifies the transition probability as a
Dirac measure. -/
theorem kernel_eq_dirac_of_isHCenter_zero (F : MetricFlow.{u} I) {H : NNReal}
    (s t : I) (hst : s ≤ t) {x : F.Slice t} {z : F.Slice s}
    (hz : F.IsHCenter H s t hst x z)
    (hzero : (H : ℝ) * ((t : ℝ) - (s : ℝ)) = 0) :
    F.kernel s t hst x = Measure.dirac z := by
  apply (metricVariance_dirac_eq_zero_iff _ _).mp
  exact le_antisymm (by simpa [IsHCenter,hzero] using hz) bot_le
/-- The only H-center of a point at its own time is the point itself. -/
theorem isHCenter_same_time_iff (F : MetricFlow.{u} I) (H : NNReal)
    (t : I) (x z : F.Slice t) : F.IsHCenter H t t le_rfl x z ↔ z = x := by
  simp [IsHCenter,F.kernel_refl,Kernel.id_apply]
end Bamler.MetricFlow
