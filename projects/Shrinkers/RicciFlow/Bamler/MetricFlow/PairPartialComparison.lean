/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceAmbientTime
import RicciFlow.Bamler.MetricFlow.PairFamilyComparison
import RicciFlow.Bamler.MetricFlow.ComparisonEnlargeAmbientTime
/-! # Intrinsic comparison with an exceptional time complement -/
open Set Filter TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace Bamler.MetricFlowPair
universe u v
/-- An actual comparison retaining all of K gives the exact intrinsic bound
sqrt(volume(I \ K)) + r on the original ambient time domain. The missing times
are the actual exceptional complement; infinite complement volume is included. -/
theorem fDistance_le_of_partial_comparison {I K : Set ℝ}
    (P : Bool → MetricFlowPair.{u} I) (hKI : K ⊆ I)
    (C : MetricFlow.Correspondence.{u, v} (fun b => (P b).flow) K) {r : ℝ}
    (D : C.AdmissibleComparison false true (P false).conjugate (P true).conjugate K r)
    (hD : D.exceptional = ∅) (hm : NullMeasurableSet (I \ K) volume) :
    fDistance (P false) (P true) K ≤ volume (I \ K) ^ (1 / (2 : ℝ)) + ENNReal.ofReal r := by
  by_cases hv : volume (I \ K) = ⊤
  · simp [hv]
  let a := Real.sqrt (volume (I \ K)).toReal
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have haeq : ENNReal.ofReal a = volume (I \ K) ^ (1 / (2 : ℝ)) := by
    rw [← ENNReal.ofReal_toReal hv,ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
      (by norm_num),← Real.sqrt_eq_rpow]
  obtain ⟨E,_,hold⟩ := C.exists_exact_ambient_time_extension hKI
  subst C
  have hvol : volume (I \ K) + volume D.exceptional ≤ ENNReal.ofReal ((a + r) ^ 2) := by
    rw [hD,measure_empty,add_zero,← ENNReal.ofReal_toReal hv]
    apply ENNReal.ofReal_le_ofReal
    have hs : a ^ 2 = (volume (I \ K)).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    nlinarith [D.positive]
  have he := D.enlargeAmbientTime hKI hm (by linarith : r ≤ a + r) hvol
  calc
    _ ≤ ENNReal.ofReal (a + r) := fDistance_le_of_family_comparison P E he
    _ = _ := by rw [ENNReal.ofReal_add ha D.positive.le,haeq]
end Bamler.MetricFlowPair
