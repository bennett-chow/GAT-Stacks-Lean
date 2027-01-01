/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Basic
import RicciFlow.Probability.Kernel.WeakContinuity

/-!
# Conjugate heat flows and weak continuity of transition probabilities
-/

open MeasureTheory ProbabilityTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A compatible family of probability measures for backward kernel evolution. -/
structure ConjugateHeatFlow (F : MetricFlow.{u} I) where
  /-- The probability measure on each time slice. -/
  probability : ∀ t, ProbabilityMeasure (F.Slice t)
  /-- Earlier measures are the backward kernel mixtures of later measures. -/
  reproduction : ∀ (s t : I) (hst : s ≤ t),
    (probability s : Measure (F.Slice s)) =
      F.kernel s t hst ∘ₘ (probability t : Measure (F.Slice t))
/-- Positive-time heat evolution of any measurable unit-interval-valued function
is continuous, by the Gaussian regularization law at T=0. -/
theorem continuous_heat_of_unitInterval (F : MetricFlow.{u} I) (s t : I) (hst : s < t)
    (u : F.Slice s → ℝ) (hu : Measurable u) (hb : ∀ y, u y ∈ Icc (0 : ℝ) 1) :
    Continuous (fun x => ∫ y, u y ∂F.kernel s t hst.le x) := by
  rcases F.gaussian_regularization s t hst 0 u hu hb (by norm_num) with hc | hf
  · obtain ⟨c,hc⟩ := hc
    simpa only [hc] using (continuous_const : Continuous (fun _ : F.Slice t => c))
  · obtain ⟨f,hf,heq⟩ := hf
    have hp := continuous_gaussianProfile.comp hf.continuous
    simpa only [Function.comp_def, ← heq] using hp
/-- At positive time separation, the real mass of every Borel set varies continuously. -/
theorem continuous_kernel_real (F : MetricFlow.{u} I) (s t : I) (hst : s < t)
    {A : Set (F.Slice s)} (hA : MeasurableSet A) :
    Continuous (fun x => (F.kernel s t hst.le x).real A) := by
  have h := continuous_heat_of_unitInterval F s t hst (A.indicator (fun _ => (1 : ℝ)))
    (measurable_const.indicator hA) (by
      intro y
      by_cases hy : y ∈ A <;> simp [hy])
  simpa only [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one] using h
/-- At positive time separation the transition probabilities vary weakly continuously. -/
theorem continuous_kernelProbability_of_lt (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) : Continuous (F.kernelProbability s t hst.le) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro A hA
  exact ((continuous_kernel_real F s t hst hA.measurableSet).continuousAt
    (x := x)).limsup_eq.le
/-- Transition probabilities vary weakly continuously, including equal-time Dirac rows. -/
theorem continuous_kernelProbability (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) : Continuous (F.kernelProbability s t hst) := by
  rcases lt_or_eq_of_le hst with hlt | rfl
  · exact continuous_kernelProbability_of_lt F s t hlt
  · apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    have heq : (fun x => ∫ y, f y ∂(F.kernelProbability s s hst x : Measure (F.Slice s))) =
        fun x => f x := by
      funext x
      change (∫ y, f y ∂F.kernel s s hst x) = f x
      rw [F.kernel_refl, Kernel.id_apply]
      simp
    rw [heq]
    exact f.continuous
/-- The transition kernel equals the existing canonical producer from its weakly
continuous probability rows. -/
theorem kernel_eq_ofContinuousProbability (F : MetricFlow.{u} I)
    (s t : I) (hst : s ≤ t) :
    F.kernel s t hst = Kernel.ofContinuousProbability (F.kernelProbability s t hst)
      (continuous_kernelProbability F s t hst) := by
  ext x A hA
  rfl
/-- Restrict a compatible conjugate heat flow to any subset of times. -/
noncomputable def ConjugateHeatFlow.restrict (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) {J : Set ℝ} (hJI : J ⊆ I) :
    (F.restrict hJI).ConjugateHeatFlow where
  probability t := μ.probability ⟨t,hJI t.property⟩
  reproduction s t hst := μ.reproduction ⟨s,hJI s.property⟩ ⟨t,hJI t.property⟩ hst
/-- The kernels from one terminal point form a conjugate heat flow on its entire past. -/
noncomputable def conjugateHeatKernel (F : MetricFlow.{u} I)
    (t : I) (x : F.Slice t) :
    (F.restrict (show I ∩ Iic (t : ℝ) ⊆ I from inter_subset_left)).ConjugateHeatFlow where
  probability s := F.kernelProbability ⟨s,s.property.1⟩ t s.property.2 x
  reproduction s r hsr := by
    change F.kernel ⟨s,s.property.1⟩ t s.property.2 x =
      F.kernel ⟨s,s.property.1⟩ ⟨r,r.property.1⟩ hsr ∘ₘ
        F.kernel ⟨r,r.property.1⟩ t r.property.2 x
    exact congrArg (fun κ => κ x)
      (F.kernel_comp ⟨s,s.property.1⟩ ⟨r,r.property.1⟩ t hsr r.property.2).symm
end Bamler.MetricFlow
