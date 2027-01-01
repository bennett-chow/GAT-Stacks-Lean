/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricMeanDistance.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.ParallelComp
/-! # Independent mean distances of kernel mixtures -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u v w
namespace MeasureTheory

/-- Independent mean distance commutes with mixtures of measurable kernels. -/
theorem metricMeanDistance_comp_kernel {A : Type u} {B : Type v} {X : Type w}
    [MeasurableSpace A] [MeasurableSpace B]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure A) (ν : Measure B) [SFinite ν]
    (κ : Kernel A X) (η : Kernel B X) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    metricMeanDistance (κ ∘ₘ μ) (η ∘ₘ ν) =
      ∫⁻ a, ∫⁻ b, metricMeanDistance (κ a) (η b) ∂ν ∂μ := by
  unfold metricMeanDistance
  rw [Measure.lintegral_bind κ.aemeasurable (by fun_prop)]
  apply lintegral_congr
  intro a
  have hbind (x : X) : (∫⁻ y, edist x y ∂(η ∘ₘ ν)) =
      ∫⁻ b, ∫⁻ y, edist x y ∂η b ∂ν :=
    Measure.lintegral_bind η.aemeasurable measurable_edist_right.aemeasurable
  simp_rw [hbind]
  rw [lintegral_lintegral_swap]
  have hm : Measurable (fun p : X × B =>
      ∫⁻ y, edist p.1 y ∂(η.prodMkLeft X) p) := by fun_prop
  exact hm.aemeasurable
/-- A pointwise additive mean-distance bound integrates to the same probability-mixture bound. -/
theorem metricMeanDistance_comp_kernel_le {X : Type u} {Y : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ ν : ProbabilityMeasure X) (κ η : Kernel X Y)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] {C : ℝ≥0∞}
    (h : ∀ x y, metricMeanDistance (κ x) (η y) ≤ edist x y + C) :
    metricMeanDistance (κ ∘ₘ (μ : Measure X)) (η ∘ₘ (ν : Measure X)) ≤
      metricMeanDistance (μ : Measure X) (ν : Measure X) + C := by
  rw [metricMeanDistance_comp_kernel]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, edist x y + C ∂(ν : Measure X) ∂(μ : Measure X) :=
      lintegral_mono (fun x => lintegral_mono (h x))
    _ = _ := by
      simp only [lintegral_add_left measurable_edist_right,
        lintegral_const, measure_univ, mul_one]
      rw [lintegral_add_left (by fun_prop)]
      simp only [lintegral_const, measure_univ, mul_one, metricMeanDistance]
/-- Independent mean distance of kernel rows is measurable in both terminal inputs. -/
theorem measurable_metricMeanDistance_kernel {A : Type u} {B : Type v} {X : Type w}
    [MeasurableSpace A] [MeasurableSpace B]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (κ : Kernel A X) (η : Kernel B X) [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    Measurable (fun p : A × B => metricMeanDistance (κ p.1) (η p.2)) := by
  have h : Measurable (fun p : A × B =>
      ∫⁻ q : X × X, edist q.1 q.2 ∂(κ ∥ₖ η) p) :=
    measurable_edist.lintegral_kernel
  have heq (p : A × B) :
      (∫⁻ q : X × X, edist q.1 q.2 ∂(κ ∥ₖ η) p) =
      metricMeanDistance (κ p.1) (η p.2) := by
    rw [Kernel.parallelComp_apply]
    exact lintegral_prod _ measurable_edist.aemeasurable
  simpa only [heq] using h

end MeasureTheory
