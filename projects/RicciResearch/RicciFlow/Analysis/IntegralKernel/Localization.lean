/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.SeededIterates
import RicciFlow.Analysis.IntegralKernel.CausalResolvent

/-!
# Localization of actual kernel integrals

If the integration measure is supported almost everywhere on a controlled set,
changing the kernel outside that set does not change the actual seeded iterates,
ordinary iterates, or scalar resolvent at endpoints inside it. In particular,
zero truncation supplies the global bounds required by generic estimates from
bounds on a compact endpoint slab. No new kernel representation is introduced.

These are equality and support laws. Genuine integrability and convergence are
supplied by their consumers, and no derivative equality is asserted at the
boundary of the controlled set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- The actual weighted spacetime measure is supported almost everywhere on its time slab.
No density regularity or mass bound is needed for this support statement. -/
theorem spacetimeMeasure_ae_time_mem {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [SFinite μ] (a b : ℝ) (ρ : ℝ × M → ℝ≥0) :
    ∀ᵐ p ∂spacetimeMeasure μ a b ρ, p.1 ∈ Icc a b := by
  have h : ∀ᵐ p : ℝ × M ∂(volume.restrict (Icc a b)).prod μ, p.1 ∈ Icc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).2
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact Eventually.of_forall fun z => hr
  exact h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- Actual seeded kernel iterates agree on a set supporting the integration measure
when both their intermediate kernels and seeds agree there. -/
theorem leftKernelIterateWithSeed_congr_on {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (S : Set X) (hS : ∀ᵐ z ∂ν, z ∈ S)
    (E E' C C' : X → X → ℝ)
    (hE : EqOn (Function.uncurry E) (Function.uncurry E') (S ×ˢ S))
    (hC : EqOn (Function.uncurry C) (Function.uncurry C') (S ×ˢ S))
    (n : ℕ) (p q : X) (hp : p ∈ S) (hq : q ∈ S) :
    leftKernelIterateWithSeed ν E C n p q = leftKernelIterateWithSeed ν E' C' n p q := by
  induction n generalizing p q with
  | zero => exact @hC (p, q) ⟨hp, hq⟩
  | succ n ih =>
    change (∫ z, E p z * leftKernelIterateWithSeed ν E C n z q ∂ν) =
      ∫ z, E' p z * leftKernelIterateWithSeed ν E' C' n z q ∂ν
    apply integral_congr_ae
    filter_upwards [hS] with z hz
    rw [show E p z = E' p z from @hE (p, z) ⟨hp, hz⟩, ih z q hz hq]

/-- Actual ordinary kernel iterates agree on a set supporting the integration measure. -/
theorem leftKernelIterate_congr_on {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (S : Set X) (hS : ∀ᵐ z ∂ν, z ∈ S)
    (E E' : X → X → ℝ)
    (hE : EqOn (Function.uncurry E) (Function.uncurry E') (S ×ˢ S))
    (n : ℕ) (p q : X) (hp : p ∈ S) (hq : q ∈ S) :
    leftKernelIterate ν E n p q = leftKernelIterate ν E' n p q := by
  rw [← leftKernelIterateWithSeed_self, ← leftKernelIterateWithSeed_self]
  exact leftKernelIterateWithSeed_congr_on ν S hS E E' E E' hE hE n p q hp hq

/-- Actual scalar resolvents agree on a set supporting the integration measure.
Convergence is not needed for this equality; the bounded causal producer supplies it separately. -/
theorem leftKernelResolvent_congr_on {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (S : Set X) (hS : ∀ᵐ z ∂ν, z ∈ S)
    (E E' : X → X → ℝ)
    (hE : EqOn (Function.uncurry E) (Function.uncurry E') (S ×ˢ S))
    (p q : X) (hp : p ∈ S) (hq : q ∈ S) :
    leftKernelResolvent ν E p q = leftKernelResolvent ν E' p q := by
  apply tsum_congr
  intro n
  rw [leftKernelIterate_congr_on ν S hS E E' hE n p q hp hq]

end MeasureTheory
