/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairZeroComparisons
import RicciFlow.Bamler.MetricFlow.PairComparisonLimits
import RicciFlow.Bamler.MetricFlow.PairQuotientDistance
/-! # Zero intrinsic distance gives an actual almost-always flow isometry
Summably small comparisons give one common conull domain containing J.
The compatible limiting slice isometries preserve all kernels and probabilities.
-/
open MeasureTheory Set Filter
open scoped ENNReal Topology
universe u
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ} (P Q : MetricFlowPair.{u} I)
/-- Zero intrinsic distance supplies an actual measure-preserving almost-always
flow isometry retaining J. The ambient time set need not be an interval. -/
theorem isAEIsometricOn_of_fDistance_eq_zero (h : fDistance P Q J = 0) :
    IsAEIsometricOn P Q J := by
  obtain ⟨C, B, E, _hEI, hE, hJ, hcommon, hgood⟩ :=
    exists_geometric_comparisons_of_fDistance_eq_zero P Q h
  have hrR : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hrR
  obtain ⟨f, hf⟩ := exists_flow_isometry_of_vanishing_comparisons P Q C B hr (I \ E)
    hcommon hgood
  let φ : AEIsometry P Q := {
    times := I \ E
    subset_left := hcommon.trans inter_subset_left
    subset_right := hcommon.trans inter_subset_right
    null_left := by
      apply measure_mono_null (t := E) _ hE
      intro t ht
      exact not_not.mp (fun h => ht.2 ⟨P.subset ht.1, h⟩)
    null_right := by
      apply measure_mono_null (t := E) _ hE
      intro t ht
      exact not_not.mp (fun h => ht.2 ⟨Q.subset ht.1, h⟩)
    iso := f
    map_probability := fun t => congrArg
      (fun m : ProbabilityMeasure (Q.flow.Slice ⟨t, (hcommon t.2).2⟩) =>
        (m : Measure (Q.flow.Slice ⟨t, (hcommon t.2).2⟩))) (hf t) }
  exact ⟨φ, hJ⟩

/-- Intrinsic distance vanishes exactly for J-retaining almost-always isometric pairs. -/
theorem fDistance_eq_zero_iff :
    fDistance P Q J = 0 ↔ IsAEIsometricOn P Q J :=
  ⟨isAEIsometricOn_of_fDistance_eq_zero P Q, IsAEIsometricOn.fDistance_eq_zero⟩
end Bamler.MetricFlowPair
