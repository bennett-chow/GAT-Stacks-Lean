/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Primal
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Projection of a parabolic transport ball onto a Gaussian line -/

noncomputable section
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- An integrable real coordinate can be unbounded. Its mean controls the
cost of every coupling, including when the full first moments are infinite. -/
theorem edist_means_le_wassersteinOnePrimal (μ ν : ProbabilityMeasure X) {F : X → ℝ}
    (hF : LipschitzWith 1 F) (hμ : Integrable F (μ : Measure X))
    (hν : Integrable F (ν : Measure X)) :
    edist (∫ x, F x ∂(μ : Measure X)) (∫ x, F x ∂(ν : Measure X)) ≤
      wassersteinOnePrimal μ ν := by
  apply le_iInf
  intro q
  apply le_iInf
  intro hq
  have hm : MeasurePreserving Prod.fst q (μ : Measure X) := ⟨measurable_fst, hq.fst_eq⟩
  have hn : MeasurePreserving Prod.snd q (ν : Measure X) := ⟨measurable_snd, hq.snd_eq⟩
  have hfst : (∫ p, F p.1 ∂q) = ∫ x, F x ∂(μ : Measure X) := by
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hF.continuous.aestronglyMeasurable]
  have hsnd : (∫ p, F p.2 ∂q) = ∫ x, F x ∂(ν : Measure X) := by
    rw [← hn.map_eq, integral_map hn.measurable.aemeasurable hF.continuous.aestronglyMeasurable]
  rw [← hfst, ← hsnd]
  exact (edist_integral_le_lintegral_edist (hm.integrable_comp_of_integrable hμ)
    (hn.integrable_comp_of_integrable hν)).trans
    (lintegral_mono fun p => by simpa using hF p.1 p.2)

/-- Backward kernels in a split Ricci flow project to Gaussians centered at
their poles. Their variances may differ because the two poles may have
different times. The Wasserstein distance controls separation of the poles. -/
theorem gaussian_line_separation_le_wassersteinOnePrimal (μ ν : ProbabilityMeasure X)
    {F : X → ℝ} (hF : LipschitzWith 1 F) {x y : ℝ} {v w : ℝ≥0}
    (hμ : Measure.map F (μ : Measure X) = gaussianReal x v)
    (hν : Measure.map F (ν : Measure X) = gaussianReal y w) :
    edist x y ≤ wassersteinOnePrimal μ ν := by
  have hm : MeasurePreserving F (μ : Measure X) (gaussianReal x v) :=
    ⟨hF.continuous.measurable, hμ⟩
  have hn : MeasurePreserving F (ν : Measure X) (gaussianReal y w) :=
    ⟨hF.continuous.measurable, hν⟩
  have h₁ : Integrable id (gaussianReal x v) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have h₂ : Integrable id (gaussianReal y w) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hmeanμ : (∫ p, F p ∂(μ : Measure X)) = x := by
    rw [← integral_id_gaussianReal (v := v) (μ := x), ← hμ]
    exact (integral_map hm.measurable.aemeasurable (f := id)
      continuous_id.aestronglyMeasurable).symm
  have hmeanν : (∫ p, F p ∂(ν : Measure X)) = y := by
    rw [← integral_id_gaussianReal (v := w) (μ := y), ← hν]
    exact (integral_map hn.measurable.aemeasurable (f := id)
      continuous_id.aestronglyMeasurable).symm
  rw [← hmeanμ, ← hmeanν]
  exact edist_means_le_wassersteinOnePrimal μ ν hF (hm.integrable_comp_of_integrable h₁)
    (hn.integrable_comp_of_integrable h₂)

end RicciFlow.VolumeDichotomy
