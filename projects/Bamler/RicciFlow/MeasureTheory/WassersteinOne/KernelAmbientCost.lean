/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.AmbientCoupling
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
/-! # Ambient transport bounded by an actual backward kernel coupling -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory.ProbabilityMeasure
/-- If one probability is the backward image of another by a Markov kernel,
the two isometric pushforwards have transport bounded by its iterated cross cost. -/
theorem wassersteinOnePrimal_map_le_kernel_cost
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Y] [CompleteSpace Y]
    [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Z] [BorelSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (hμ : (μ : Measure X) = κ ∘ₘ (ν : Measure Y))
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    wassersteinOnePrimal (μ.map i) (ν.map j) ≤
      ∫⁻ y, ∫⁻ x, edist (i x) (j y) ∂κ y ∂(ν : Measure Y) := by
  let q := ((ν : Measure Y).compProd κ).map Prod.swap
  have hq : q.IsCoupling (μ : Measure X) ν := by
    have h : ((ν : Measure Y).compProd κ).IsCoupling (ν : Measure Y) μ :=
      ⟨Measure.fst_compProd _ _, by rw [Measure.snd_compProd, hμ]⟩
    exact h.swap
  have hm : Measurable (fun p : X × Y => edist (i p.1) (j p.2)) :=
    measurable_edist.comp ((hi.continuous.measurable.comp measurable_fst).prodMk
      (hj.continuous.measurable.comp measurable_snd))
  calc
    _ ≤ ∫⁻ p, edist (i p.1) (j p.2) ∂q :=
      wassersteinOnePrimal_map_le_coupling_cost μ ν hq hi hj
    _ = _ := by
      dsimp only [q]
      rw [lintegral_map hm measurable_swap]
      exact Measure.lintegral_compProd (hm.comp measurable_swap)
end MeasureTheory.ProbabilityMeasure
