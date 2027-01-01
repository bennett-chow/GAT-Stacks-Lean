/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import RicciFlow.MeasureTheory.WassersteinOne.Isometry

/-! # Transport under the actual conjugate-support inclusion -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
universe u
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} {F : MetricFlow.{u} I} (μ : F.ConjugateHeatFlow)

/-- Actual support inclusion preserves every kernel probability row. -/
theorem ofConjugateHeatFlowSupport_map_kernelProbability (s t : I) (hst : s ≤ t)
    (x : (ofConjugateHeatFlowSupport μ).flow.Slice t) :
    ((ofConjugateHeatFlowSupport μ).flow.kernelProbability s t hst x).map Subtype.val =
      F.kernelProbability s t hst x.val := by
  apply Subtype.ext
  exact ofConjugateHeatFlowSupport_map_kernel μ s t hst x

/-- Support inclusion preserves transport between rows with any admitted terminal times. -/
theorem ofConjugateHeatFlowSupport_wassersteinOnePrimal_kernel
    (s t v : I) (hst : s ≤ t) (hsv : s ≤ v)
    (x : (ofConjugateHeatFlowSupport μ).flow.Slice t)
    (y : (ofConjugateHeatFlowSupport μ).flow.Slice v) :
    wassersteinOnePrimal ((ofConjugateHeatFlowSupport μ).flow.kernelProbability s t hst x)
      ((ofConjugateHeatFlowSupport μ).flow.kernelProbability s v hsv y) =
    wassersteinOnePrimal (F.kernelProbability s t hst x.val)
      (F.kernelProbability s v hsv y.val) := by
  rw [← ofConjugateHeatFlowSupport_map_kernelProbability μ,
    ← ofConjugateHeatFlowSupport_map_kernelProbability μ]
  exact (wassersteinOnePrimal_map_eq _ _ isometry_subtype_coe).symm

/-- The actual support inclusion preserves P-star membership, including admitted endpoints. -/
theorem mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
    (x y : (ofConjugateHeatFlowSupport μ).flow.SpaceTime)
    (A Tminus Tplus : ℝ≥0) (hb : (x.time : ℝ) - Tminus ∈ I) :
    y ∈ (ofConjugateHeatFlowSupport μ).flow.parabolicNeighborhood x A Tminus Tplus hb ↔
      (⟨y.time, y.point.val⟩ : F.SpaceTime) ∈
        F.parabolicNeighborhood ⟨x.time, x.point.val⟩ A Tminus Tplus hb := by
  unfold MetricFlow.parabolicNeighborhood
  apply exists_congr
  intro hy
  rw [ofConjugateHeatFlowSupport_wassersteinOnePrimal_kernel]
end Bamler.MetricFlowPair
