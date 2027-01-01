/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianProfile
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Metric flows with the exact Gaussian regularization law
-/

open MeasureTheory ProbabilityTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u

namespace Bamler
/-- Bamler's metric flow over an arbitrary set of real times, with complete separable
slices, normalized reproducing kernels, and the Gaussian heat regularization law. -/
structure MetricFlow (I : Set ℝ) where
  /-- The family of time slices; the space-time carrier is its dependent sum. -/
  Slice : I → Type u
  /-- The distance on each slice. -/
  metric : ∀ t, MetricSpace (Slice t)
  /-- Each slice is complete. -/
  complete : ∀ t, CompleteSpace (Slice t)
  /-- Each slice is separable. -/
  separable : ∀ t, SeparableSpace (Slice t)
  /-- The measurable structure on each slice. -/
  measurableSpace : ∀ t, MeasurableSpace (Slice t)
  /-- The slice measurable structures are their Borel structures. -/
  borelSpace : ∀ t, BorelSpace (Slice t)
  /-- Backward transition kernels, from the later slice to the earlier slice. -/
  kernel : ∀ (s t : I), s ≤ t → Kernel (Slice t) (Slice s)
  /-- Every transition row is a probability measure. -/
  markov : ∀ s t hst, IsMarkovKernel (kernel s t hst)
  /-- Equal-time transition is the point mass at the starting point. -/
  kernel_refl : ∀ t, kernel t t le_rfl = Kernel.id
  /-- Backward transitions reproduce by kernel composition. -/
  kernel_comp : ∀ (r s t : I) (hrs : r ≤ s) (hst : s ≤ t),
    (kernel r s hrs) ∘ₖ (kernel s t hst) = kernel r t (hrs.trans hst)
  /-- The exact Gaussian regularization law, including zero initial time parameter
  and the constant-output alternative. -/
  gaussian_regularization : ∀ (s t : I) (hst : s < t) (T : NNReal)
    (u : Slice s → ℝ), Measurable u → (∀ y, u y ∈ Icc (0 : ℝ) 1) →
    (0 < T → ∃ f : Slice s → ℝ, LipschitzWith (NNReal.sqrt T)⁻¹ f ∧
      ∀ y, u y = gaussianProfile (f y)) →
    (∃ c : ℝ, ∀ x, (∫ y, u y ∂kernel s t hst.le x) = c) ∨
    ∃ f : Slice t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ f ∧
      ∀ x, (∫ y, u y ∂kernel s t hst.le x) = gaussianProfile (f x)
attribute [instance] MetricFlow.metric MetricFlow.complete MetricFlow.separable
  MetricFlow.measurableSpace MetricFlow.borelSpace MetricFlow.markov
end Bamler

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A transition row as an actual probability measure. -/
noncomputable def kernelProbability (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) (x : F.Slice t) : ProbabilityMeasure (F.Slice s) :=
  (F.kernel s t hst x).toProbabilityMeasure
/-- Restrict a metric flow to any subset of its time domain. -/
noncomputable def restrict (F : MetricFlow.{u} I) {J : Set ℝ} (hJI : J ⊆ I) :
    MetricFlow.{u} J where
  Slice t := F.Slice ⟨t,hJI t.property⟩
  metric _ := F.metric _
  complete _ := F.complete _
  separable _ := F.separable _
  measurableSpace _ := F.measurableSpace _
  borelSpace _ := F.borelSpace _
  kernel s t hst := F.kernel ⟨s,hJI s.property⟩ ⟨t,hJI t.property⟩ hst
  markov _ _ _ := F.markov _ _ _
  kernel_refl _ := F.kernel_refl _
  kernel_comp _ _ _ hrs hst := F.kernel_comp _ _ _ hrs hst
  gaussian_regularization _ _ hst T u hu hbound hinit :=
    F.gaussian_regularization _ _ hst T u hu hbound hinit
/-- The one-point metric flow on any set of times. -/
noncomputable def onePoint (I : Set ℝ) : MetricFlow.{0} I where
  Slice _ := PUnit.{1}
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel _ _ _ := Kernel.id
  markov _ _ _ := inferInstance
  kernel_refl _ := rfl
  kernel_comp _ _ _ _ _ := by simp
  gaussian_regularization _ _ _ _ u _ _ _ := by
    left
    refine ⟨u PUnit.unit, fun x => ?_⟩
    simp [Kernel.id_apply, Subsingleton.elim x PUnit.unit]
end Bamler.MetricFlow
