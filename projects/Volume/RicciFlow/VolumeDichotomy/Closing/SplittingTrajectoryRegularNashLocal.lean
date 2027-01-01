/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Entropy.NashBasepoint
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The actual pointed Nash entropy from its Gaussian core

Bamler III v2, `Thm_NN_in_limit_c`, uses a lower bound for the normalized
potential to discard a small probability tail before blowing up at a regular
pole. This module gives that step for the original closed representatives.
It does not interchange a source-row limit with the small-age limit.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Manifold
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- A lower potential bound controls the unknown entropy contribution outside
an arbitrary measurable core by its actual probability mass. -/
theorem potential_expectation_ge_core_sub_tail
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {F : X → ℝ} (hF : Integrable F μ) {B : Set X} (hB : MeasurableSet B)
    {C : ℝ} (hlower : ∀ᵐ x ∂μ, -C ≤ F x) :
    (∫ x in B, F x ∂μ) - C * μ.real Bᶜ ≤ ∫ x, F x ∂μ := by
  have htail : -C * μ.real Bᶜ ≤ ∫ x in Bᶜ, F x ∂μ := by
    calc
      -C * μ.real Bᶜ = ∫ _ in Bᶜ, (-C : ℝ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
        ring
      _ ≤ _ := integral_mono_ae (integrable_const _) hF.integrableOn
        (ae_restrict_of_ae hlower)
  have hsplit := integral_add_compl hB hF
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact physical pointed-entropy lower bound, with the original kernel,
pole, sample time and probability unchanged. -/
theorem pointedNashEntropy_ge_core_sub_tail
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (p : M) {B : Set M} (hB : MeasurableSet B) {C : ℝ}
    (hlower : ∀ᵐ y ∂conjugateKernelMeasure g K t p s,
      -C ≤ kernelPotential g K s t p y) :
    (∫ y in B, kernelPotential g K s t p y ∂conjugateKernelMeasure g K t p s) -
        C * (conjugateKernelMeasure g K t p s).real Bᶜ -
        (Module.finrank ℝ E : ℝ) / 2 ≤ pointedNashEntropy g K s t p := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb p
  have hi : Integrable (kernelPotential g K s t p) (conjugateKernelMeasure g K t p s) :=
    (kernelPotential_contMDiff hK has hst htb p).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [pointedNashEntropy_eq_integral_potential hK has hst htb p]
  linarith [potential_expectation_ge_core_sub_tail hi hB hlower]

/-- Gaussian-core potential expectation and small probability tail imply a
quantitative lower bound for the same actual closed pointed Nash entropy. -/
theorem pointedNashEntropy_ge_neg_of_core_and_tail
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (p : M) {B : Set M} (hB : MeasurableSet B) {C ε : ℝ} (hC : 0 ≤ C)
    (hlower : ∀ᵐ y ∂conjugateKernelMeasure g K t p s,
      -C ≤ kernelPotential g K s t p y)
    (hcore : (Module.finrank ℝ E : ℝ) / 2 - ε ≤
      ∫ y in B, kernelPotential g K s t p y ∂conjugateKernelMeasure g K t p s)
    (htail : (conjugateKernelMeasure g K t p s).real Bᶜ ≤ ε) :
    -(C + 1) * ε ≤ pointedNashEntropy g K s t p := by
  have h := pointedNashEntropy_ge_core_sub_tail hK has hst htb p hB hlower
  have hm := mul_le_mul_of_nonneg_left htail hC
  linarith

end RicciFlow.VolumeDichotomy.Closing
