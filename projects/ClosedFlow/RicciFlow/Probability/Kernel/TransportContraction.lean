/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Mixture
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
/-! # Transport contraction and composition from common probability limits -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v
namespace ProbabilityTheory.Kernel
/-- A rowwise Wasserstein contraction contracts arbitrary probability mixtures,
including infinite first moments. Only the target needs to be complete and
metric; the source may be an incomplete pseudometric space. -/
theorem wassersteinOnePrimal_comp_le_of_row_contraction
    {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (hk : ∀ y z, wassersteinOnePrimal (κ y).toProbabilityMeasure
      (κ z).toProbabilityMeasure ≤ edist y z)
    (μ ν : ProbabilityMeasure Y) :
    wassersteinOnePrimal (κ ∘ₘ (μ : Measure Y)).toProbabilityMeasure
      (κ ∘ₘ (ν : Measure Y)).toProbabilityMeasure ≤ wassersteinOnePrimal μ ν := by
  rw [wassersteinOnePrimal_eq_wassersteinOne, wassersteinOne_le_iff]
  intro f hf
  let g (y : Y) := ∫ x, f x ∂κ y
  have hg : LipschitzWith 1 g := by
    intro y z
    simp only [ENNReal.coe_one, one_mul]
    exact ((edist_integral_le_wassersteinOne (κ y).toProbabilityMeasure
      (κ z).toProbabilityMeasure f hf).trans
      (wassersteinOne_le_wassersteinOnePrimal _ _)).trans (hk y z)
  have hb (y : Y) : ‖g y‖ ≤ ‖f‖ := by
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall f.norm_coe_le_norm)).trans
      (by simp)
  let g' : BoundedContinuousFunction Y ℝ := BoundedContinuousFunction.mkOfBound
    ⟨g, hg.continuous⟩ (2 * ‖f‖) (fun y z =>
      (dist_le_norm_add_norm (g y) (g z)).trans (by linarith [hb y, hb z]))
  simp only [Measure.coe_toProbabilityMeasure]
  rw [Measure.integral_kernel_comp (μ : Measure Y) κ f (f.integrable _),
    Measure.integral_kernel_comp (ν : Measure Y) κ f (f.integrable _)]
  exact (ofReal_integral_sub_le_wassersteinOne μ ν g' hg).trans
    (wassersteinOne_le_wassersteinOnePrimal μ ν)
/-- An exact composition law on common approximating probability measures
passes to their Wasserstein limits. The same approximating indices must work
for both limits, but neither finite moments nor source completeness are needed. -/
theorem comp_eq_of_common_probability_limits
    {X Y T A : Type*}
    [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [MeasurableSpace T]
    (κ : Kernel Y X) (β : Kernel T Y) (η : Kernel T X)
    [IsMarkovKernel κ] [IsMarkovKernel β] [IsMarkovKernel η]
    (hk : ∀ y z, wassersteinOnePrimal (κ y).toProbabilityMeasure
      (κ z).toProbabilityMeasure ≤ edist y z)
    (μ : A → ProbabilityMeasure Y) (ν : A → ProbabilityMeasure X)
    (hcomp : ∀ a, κ ∘ₘ (μ a : Measure Y) = (ν a : Measure X))
    (happrox : ∀ t, ∃ p : ℕ → A,
      Tendsto (fun n => wassersteinOnePrimal (μ (p n)) (β t).toProbabilityMeasure)
        atTop (𝓝 0) ∧
      Tendsto (fun n => wassersteinOnePrimal (ν (p n)) (η t).toProbabilityMeasure)
        atTop (𝓝 0)) :
    κ ∘ₖ β = η := by
  apply Kernel.ext
  intro t
  obtain ⟨p, hp, hq⟩ := happrox t
  have hh : Tendsto (fun n => wassersteinOnePrimal
      (κ ∘ₘ (μ (p n) : Measure Y)).toProbabilityMeasure
      (κ ∘ₘ β t).toProbabilityMeasure) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun _ => bot_le) (fun n =>
        wassersteinOnePrimal_comp_le_of_row_contraction κ hk (μ (p n)) (β t).toProbabilityMeasure)
  have he (n : ℕ) : (κ ∘ₘ (μ (p n) : Measure Y)).toProbabilityMeasure = ν (p n) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact hcomp (p n)
  simp only [he] at hh
  exact congrArg (fun q : ProbabilityMeasure X => (q : Measure X))
    (tendsto_nhds_unique (tendsto_of_wassersteinOnePrimal_tendsto_zero hh)
      (tendsto_of_wassersteinOnePrimal_tendsto_zero hq))
end ProbabilityTheory.Kernel
