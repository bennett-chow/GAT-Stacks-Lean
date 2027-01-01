/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Transport
import RicciFlow.Bamler.MetricFlow.ConjugateEvolution
import RicciFlow.Bamler.MetricFlow.SupportApproximation

/-! # Transport estimates for backward kernel mixtures

Bamler, Inventiones 2023, Proposition 3.16(b), for backward kernel mixtures of arbitrary terminal
probability measures. These are the conjugate heat flows on `𝒳_{≤t}` with those terminal
probabilities:
- **Contraction.** Mixing two terminal probability measures with the backward kernel `ν_{·;s}`
  does not increase their primal transport distance (`wassersteinOnePrimal_comp_le`).
- **Finite distance to point masses.** On an `H`-concentrated flow, every transition probability is
  at finite primal transport distance from every point mass
  (`wassersteinOnePrimal_dirac_kernelProbability_ne_top`).
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- Backward kernel mixtures contract the primal transport distance between terminal probability
measures. -/
theorem wassersteinOnePrimal_comp_le (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (μ ν : ProbabilityMeasure (F.Slice t)) :
    wassersteinOnePrimal (F.kernel s t hst ∘ₘ (μ : Measure (F.Slice t))).toProbabilityMeasure
      (F.kernel s t hst ∘ₘ (ν : Measure (F.Slice t))).toProbabilityMeasure ≤
      wassersteinOnePrimal μ ν := by
  let G := F.restrict (show I ∩ Iic (t : ℝ) ⊆ I from inter_subset_left)
  let T : ↥(I ∩ Iic (t : ℝ)) := ⟨t, t.2, mem_Iic.mpr le_rfl⟩
  let B : ↥(I ∩ Iic (t : ℝ)) := ⟨s, s.2, mem_Iic.mpr hst⟩
  have hT (ρ : ProbabilityMeasure (F.Slice t)) :
      (G.conjugateHeatFlowOfTerminal T (fun r => r.2.2) ρ).probability T = ρ :=
    G.conjugateHeatFlowOfTerminal_terminal T (fun r => r.2.2) ρ
  calc _ = wassersteinOnePrimal
        ((G.conjugateHeatFlowOfTerminal T (fun r => r.2.2) μ).probability B)
        ((G.conjugateHeatFlowOfTerminal T (fun r => r.2.2) ν).probability B) := rfl
    _ ≤ wassersteinOnePrimal
        ((G.conjugateHeatFlowOfTerminal T (fun r => r.2.2) μ).probability T)
        ((G.conjugateHeatFlowOfTerminal T (fun r => r.2.2) ν).probability T) :=
      ConjugateHeatFlow.wassersteinOnePrimal_le G _ _ B T hst
    _ = wassersteinOnePrimal μ ν := by rw [hT, hT]; rfl

/-- On an `H`-concentrated flow, every transition probability is at finite primal transport
distance from every point mass. -/
theorem wassersteinOnePrimal_dirac_kernelProbability_ne_top (F : MetricFlow.{u} I) {H : NNReal}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (x : F.Slice t) (y : F.Slice s) :
    wassersteinOnePrimal (Measure.dirac y).toProbabilityMeasure (F.kernelProbability s t hst x) ≠
      ∞ := by
  rw [wassersteinOnePrimal_comm]
  exact F.wassersteinOnePrimal_kernel_dirac_ne_top hF s t hst x y

end Bamler.MetricFlow
