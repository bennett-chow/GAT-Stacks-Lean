/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFutureCompletion
import RicciFlow.Bamler.MetricFlow.ConjugateVarianceBoundary
import RicciFlow.MeasureTheory.MetricVariance.Isometry
/-! # Exact variance control on future completions -/
open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.FutureCompletion
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}
/-- Every old distinguished self-variance is preserved exactly by completion. -/
theorem extendConjugate_variance_old (C : FutureCompletion F)
    (μ : F.ConjugateHeatFlow) (t : I) :
    (C.extendConjugate μ).variance ⟨t,subset_rightLimitClosure I t.2⟩ = μ.variance t := by
  let e : F.Slice t ≃ᵢ C.flow.Slice ⟨t,subset_rightLimitClosure I t.2⟩ := C.embedding.slice t
  have hp : ((C.extendConjugate μ).probability ⟨t,subset_rightLimitClosure I t.2⟩ :
        Measure (C.flow.Slice ⟨t,subset_rightLimitClosure I t.2⟩)) =
      (μ.probability t : Measure (F.Slice t)).map e := C.extendConjugate_probability_old μ t
  unfold ConjugateHeatFlow.variance
  rw [hp]
  exact metricVariance_map_isometry _ _ e.isometry

/-- An original affine past variance bound B+H*(T-t) extends with the SAME
constants to every completed strict-past time, when the completion is H-concentrated. -/
theorem extendConjugate_variance_le (C : FutureCompletion F)
    (μ : F.ConjugateHeatFlow) {H : NNReal} (hH : C.flow.IsHConcentrated H)
    {T B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ t : I, (t : ℝ) < T → μ.variance t ≤ ENNReal.ofReal (B + (H : ℝ) * (T - t)))
    (s : rightLimitClosure I) (hs : (s : ℝ) < T) :
    (C.extendConjugate μ).variance s ≤ ENNReal.ofReal (B + (H : ℝ) * (T - s)) := by
  obtain ⟨t,ht,hst,htT⟩ := mem_rightLimitClosure_iff.mp s.property (T-s) (sub_pos.mpr hs)
  have htT' : t < T := by linarith
  let tI : I := ⟨t,ht⟩
  let tC : rightLimitClosure I := ⟨t,subset_rightLimitClosure I ht⟩
  calc
    _ ≤ (C.extendConjugate μ).variance tC + ENNReal.ofReal ((H : ℝ) * (t-s)) :=
      C.flow.variance_le hH _ _ s tC hst
    _ = μ.variance tI + ENNReal.ofReal ((H : ℝ) * (t-s)) := by
      rw [C.extendConjugate_variance_old μ tI]
    _ ≤ ENNReal.ofReal (B + (H : ℝ) * (T-t)) + ENNReal.ofReal ((H : ℝ) * (t-s)) :=
      add_le_add (hv tI htT') le_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ B + (H : ℝ) * (T-t))
        (by positivity : 0 ≤ (H : ℝ) * (t-s))]
      congr 1
      ring
end Bamler.MetricFlow.FutureCompletion
