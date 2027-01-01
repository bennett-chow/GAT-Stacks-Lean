/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.DualTransport
import RicciFlow.MeasureTheory.WassersteinOne.Duality

/-! # Primal transport contraction for metric flows

Bamler journal Proposition 3.16(b,c), with the actual coupling-infimum distance.
Extended Kantorovich–Rubinstein equality transfers the proved heat-pairing estimates.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure Set
open scoped ENNReal
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The primal transport distance between conjugate heat flows is nondecreasing in time. -/
theorem ConjugateHeatFlow.wassersteinOnePrimal_le (F : MetricFlow.{u} I) (μ ν : F.ConjugateHeatFlow)
    (s t : I) (hst : s ≤ t) :
    wassersteinOnePrimal (μ.probability s) (ν.probability s) ≤
      wassersteinOnePrimal (μ.probability t) (ν.probability t) := by
  simpa only [wassersteinOnePrimal_eq_wassersteinOne] using
    ConjugateHeatFlow.wassersteinOne_le F μ ν s t hst

/-- Backward transition kernels contract terminal point distances in primal transport. -/
theorem wassersteinOnePrimal_kernel_le_edist (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    wassersteinOnePrimal (F.kernelProbability s t hst x) (F.kernelProbability s t hst y) ≤
      edist x y := by
  rw [wassersteinOnePrimal_eq_wassersteinOne]
  exact F.wassersteinOne_kernel_le_edist s t hst x y

/-- The primal distance between two backward kernels is nondecreasing in the earlier time. -/
theorem wassersteinOnePrimal_kernel_mono (F : MetricFlow.{u} I)
    (s r t : I) (hsr : s ≤ r) (hrt : r ≤ t) (x y : F.Slice t) :
    wassersteinOnePrimal (F.kernelProbability s t (hsr.trans hrt) x)
      (F.kernelProbability s t (hsr.trans hrt) y) ≤
    wassersteinOnePrimal (F.kernelProbability r t hrt x)
      (F.kernelProbability r t hrt y) := by
  exact ConjugateHeatFlow.wassersteinOnePrimal_le
    (F.restrict (show I ∩ Iic (t : ℝ) ⊆ I from inter_subset_left))
    (F.conjugateHeatKernel t x) (F.conjugateHeatKernel t y)
    ⟨s, s.property, hsr.trans hrt⟩ ⟨r, r.property, hrt⟩ hsr
end Bamler.MetricFlow
