/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import Mathlib.Probability.Kernel.Composition.ParallelComp
import Mathlib.Probability.Kernel.Composition.MeasureComp
/-! # Actual independent pushforwards of couplings -/
universe u v w q a
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace MeasureTheory.Measure
/-- Applying two actual Markov kernels independently to the coordinates of an
actual coupling gives a coupling of the actual pushed probabilities. -/
theorem IsCoupling.parallelComp
    {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    {q : Measure (X × Y)} {μ : Measure X} {ν : Measure Y} (hq : q.IsCoupling μ ν)
    (κ : Kernel X X') (η : Kernel Y Y') [IsMarkovKernel κ] [IsMarkovKernel η] :
    ((κ ∥ₖ η) ∘ₘ q).IsCoupling (κ ∘ₘ μ) (η ∘ₘ ν) := by
  constructor
  · ext s hs
    rw [Measure.fst_apply hs, Measure.bind_apply (measurable_fst hs)
      (κ ∥ₖ η).aemeasurable, Measure.bind_apply hs κ.aemeasurable]
    have he (z : X × Y) : (κ ∥ₖ η) z (Prod.fst ⁻¹' s) = κ z.1 s := by
      rw [Kernel.parallelComp_apply]
      have hp : (Prod.fst ⁻¹' s : Set (X' × Y')) = s ×ˢ univ := by ext p; simp
      rw [hp]
      rw [Measure.prod_prod, measure_univ, mul_one]
    simp_rw [he]
    rw [← hq.fst_eq]
    exact (lintegral_map (κ.measurable_coe hs) measurable_fst).symm
  · ext s hs
    rw [Measure.snd_apply hs, Measure.bind_apply (measurable_snd hs)
      (κ ∥ₖ η).aemeasurable, Measure.bind_apply hs η.aemeasurable]
    have he (z : X × Y) : (κ ∥ₖ η) z (Prod.snd ⁻¹' s) = η z.2 s := by
      rw [Kernel.parallelComp_apply]
      have hp : (Prod.snd ⁻¹' s : Set (X' × Y')) = univ ×ˢ s := by ext p; simp
      rw [hp]
      rw [Measure.prod_prod, measure_univ, one_mul]
    simp_rw [he]
    rw [← hq.snd_eq]
    exact (lintegral_map (η.measurable_coe hs) measurable_snd).symm
/-- Actual Tonelli formula for the parallel pushforward coupling, retaining the
original coupling and both original Markov rows. -/
theorem lintegral_parallelComp
    {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']
    (q : Measure (X × Y)) (κ : Kernel X X') (η : Kernel Y Y')
    [IsMarkovKernel κ] [IsMarkovKernel η]
    (f : X' × Y' → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂(κ ∥ₖ η) ∘ₘ q) =
      ∫⁻ z, ∫⁻ x, ∫⁻ y, f (x,y) ∂η z.2 ∂κ z.1 ∂q := by
  rw [Measure.lintegral_bind (κ ∥ₖ η).aemeasurable hf.aemeasurable]
  apply lintegral_congr
  intro z
  exact Kernel.lintegral_parallelComp z hf
end MeasureTheory.Measure
