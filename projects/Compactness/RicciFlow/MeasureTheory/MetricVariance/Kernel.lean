/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Variance of mixtures of kernels
-/

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal

universe u v w

namespace MeasureTheory
/-- The variance of two kernel mixtures is the independent mixture of their pairwise
variances. The identity includes infinite moments. -/
theorem metricVariance_comp_kernel {A : Type u} {B : Type v} {X : Type w}
    [MeasurableSpace A] [MeasurableSpace B]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    (κ : Kernel A X) (η : Kernel B X) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    metricVariance (κ ∘ₘ μ) (η ∘ₘ ν) =
      ∫⁻ a, ∫⁻ b, metricVariance (κ a) (η b) ∂ν ∂μ := by
  unfold metricVariance
  rw [Measure.lintegral_bind κ.aemeasurable (by fun_prop)]
  apply lintegral_congr
  intro a
  have hbind (x : X) : (∫⁻ y, edist x y ^ 2 ∂(η ∘ₘ ν)) =
      ∫⁻ b, ∫⁻ y, edist x y ^ 2 ∂η b ∂ν :=
    Measure.lintegral_bind η.aemeasurable (measurable_edist_right.pow_const 2).aemeasurable
  simp_rw [hbind]
  rw [lintegral_lintegral_swap]
  have hm : Measurable (fun p : X × B =>
      ∫⁻ y, edist p.1 y ^ 2 ∂(η.prodMkLeft X) p) := by fun_prop
  exact hm.aemeasurable
/-- A pointwise additive variance bound for kernels integrates to the same bound
for mixtures of probability measures. -/
theorem metricVariance_comp_kernel_le {X : Type u} {Y : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ ν : ProbabilityMeasure X) (κ η : Kernel X Y)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] {C : ℝ≥0∞}
    (h : ∀ x y, metricVariance (κ x) (η y) ≤ edist x y ^ 2 + C) :
    metricVariance (κ ∘ₘ (μ : Measure X)) (η ∘ₘ (ν : Measure X)) ≤
      metricVariance (μ : Measure X) (ν : Measure X) + C := by
  rw [metricVariance_comp_kernel]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, edist x y ^ 2 + C ∂(ν : Measure X) ∂(μ : Measure X) :=
      lintegral_mono (fun x => lintegral_mono (h x))
    _ = _ := by
      simp only [lintegral_add_left (measurable_edist_right.pow_const 2),
        lintegral_const, measure_univ, mul_one]
      rw [lintegral_add_left (by fun_prop)]
      simp only [lintegral_const, measure_univ, mul_one, metricVariance]
/-- Independent-pair variance of two measurable kernels is measurable in both inputs. -/
theorem measurable_metricVariance_kernel {A : Type u} {B : Type v} {X : Type w}
    [MeasurableSpace A] [MeasurableSpace B]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (κ : Kernel A X) (η : Kernel B X) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    Measurable (fun p : A × B => metricVariance (κ p.1) (η p.2)) := by
  have h : Measurable (fun p : A × B =>
      ∫⁻ q : X × X, edist q.1 q.2 ^ 2 ∂(κ ∥ₖ η) p) :=
    (measurable_edist.pow_const 2).lintegral_kernel
  have heq (p : A × B) :
      (∫⁻ q : X × X, edist q.1 q.2 ^ 2 ∂(κ ∥ₖ η) p) =
      metricVariance (κ p.1) (η p.2) := by
    rw [Kernel.parallelComp_apply]
    exact lintegral_prod _ (measurable_edist.pow_const 2).aemeasurable
  simpa only [heq] using h
end MeasureTheory
