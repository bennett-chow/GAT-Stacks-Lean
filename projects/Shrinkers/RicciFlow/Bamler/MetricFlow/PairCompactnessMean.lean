/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateMeanDistance
import RicciFlow.Bamler.MetricFlow.PairCompactnessVariance
/-! # Original-time variance and mean bounds in the controlled class -/
universe u
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} {P : MetricFlowPair.{u} I} {H V : NNReal} {b : ℝ → ℝ} {r : ℝ}
/-- A fully retained controlled pair has the exact propagated variance bound at EVERY
original time, including a retained supremum. Both Definition 7.1 alternatives are used. -/
theorem CompactnessBounds.variance_le
    (h : P.CompactnessBounds I H V b r) (hI : OrdConnected I) (hbounded : BddAbove I)
    (t : P.times) :
    P.conjugate.variance t ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t)) := by
  have htT := le_csSup hbounded (P.subset t.2)
  rcases htT.eq_or_lt with heq | hlt
  · have htop : sSup I ∈ I := heq ▸ P.subset t.2
    have htime : t = (⟨sSup I,h.fully htop⟩ : P.times) := Subtype.ext heq
    rw [htime]
    simpa only [MetricFlow.ConjugateHeatFlow.variance,sub_self,mul_zero,add_zero] using
      (h.terminal htop).1
  · exact h.variance_le_of_lt hI hbounded t hlt

/-- The actual distinguished mean has the sharp pointwise bound inherited from
Definition 7.1 and concentration. -/
theorem CompactnessBounds.meanDistance_le
    (h : P.CompactnessBounds I H V b r) (hI : OrdConnected I) (hbounded : BddAbove I)
    (t : P.times) :
    P.conjugate.meanDistance t ≤ Real.sqrt ((V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t)) := by
  have hv := h.variance_le hI hbounded t
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  refine (P.conjugate.meanDistance_le_sqrt_variance t hfin).trans (Real.sqrt_le_sqrt ?_)
  have hnonneg : 0 ≤ (V : ℝ) * r ^ 2 + (H : ℝ) * (sSup I - t) :=
    add_nonneg (mul_nonneg V.property (sq_nonneg r))
      (mul_nonneg H.property (sub_nonneg.mpr (le_csSup hbounded (P.subset t.2))))
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hv

end Bamler.MetricFlowPair
