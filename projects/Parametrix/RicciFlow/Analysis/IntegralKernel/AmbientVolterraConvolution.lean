/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.AmbientResolventIdentity
import RicciFlow.Analysis.IntegralKernel.AmbientCausalRestriction
import RicciFlow.Analysis.IntegralKernel.TimeSlabDensity

/-! # Genuine time--space Volterra convolutions on the original slab -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped NNReal ENNReal Topology
namespace MeasureTheory
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [CompactSpace M]

/-- Each original scalar recursion is a genuine time--space integral on
exactly the causal portion of the original integration slab. -/
theorem ambient_leftKernelIterate_succ_slice_integral
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hc : ContinuousOn (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (x y : ℝ × M) (hx : x.1 ∈ O) (hy : y.1 ∈ O) (n : ℕ) :
    leftKernelIterate (spacetimeMeasure μ a b ρ) R (n + 1) x y =
      ∫ r in Icc a b ∩ Ioo y.1 x.1, ∫ z,
        R x (r, z) * leftKernelIterate (spacetimeMeasure μ a b ρ) R n (r, z) y
          ∂μ.withDensity (fun z => (ρ (r, z) : ℝ≥0∞)) := by
  have hi := ambient_leftKernelIterate_integrable_product μ a b V hab ρ hρ hmass
    hO hOI hJ R hc hz n x y hx hy
  rw [ambient_leftKernelIterate_succ_restrict μ a b hab ρ hO hOI hJ R hz n x y hx hy]
  simpa only [← inter_assoc, inter_self] using
    integral_restrict_spacetimeMeasure_eq_slice_integral μ a b ρ hρ
      (fun z => R x z * leftKernelIterate (spacetimeMeasure μ a b ρ) R n z y) hi
      (Icc a b ∩ Ioo y.1 x.1) (measurableSet_Icc.inter measurableSet_Ioo)

/-- The actual infinite correction satisfies the scalar Volterra equation
with the original slice measures and the precise causal time restriction. -/
theorem ambient_leftKernelResolvent_slice_identity
    (μ : Measure M) [SFinite μ] (a b V : ℝ) (hab : a ≤ b) (hV : 0 ≤ V)
    (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    {O : Set ℝ} (hO : IsOpen O) (hOI : OrdConnected O) (hJ : Icc a b ⊆ O)
    (R : (ℝ × M) → (ℝ × M) → ℝ)
    (hc : ContinuousOn (Function.uncurry R) ((O ×ˢ univ) ×ˢ (O ×ˢ univ)))
    (hz : ∀ x ∈ O ×ˢ (univ : Set M), ∀ y ∈ O ×ˢ (univ : Set M),
      x.1 ≤ y.1 → R x y = 0)
    (x y : ℝ × M) (hx : x.1 ∈ O) (hy : y.1 ∈ O) :
    R x y + leftKernelResolvent (spacetimeMeasure μ a b ρ) R x y +
      (∫ r in Icc a b ∩ Ioo y.1 x.1, ∫ z,
        R x (r, z) * leftKernelResolvent (spacetimeMeasure μ a b ρ) R (r, z) y
          ∂μ.withDensity (fun z => (ρ (r, z) : ℝ≥0∞))) = 0 := by
  obtain ⟨hi, he⟩ := ambient_leftKernelResolvent_identity μ a b V hab hV ρ hρ hmass
    hO hOI hJ R hc hz x y hx hy
  rw [ambient_leftKernelResolvent_convolution_restrict μ a b hab ρ hO hOI hJ R hz
    x y hx hy] at he
  have hint := integral_restrict_spacetimeMeasure_eq_slice_integral μ a b ρ hρ
    (fun z => R x z * leftKernelResolvent (spacetimeMeasure μ a b ρ) R z y) hi
    (Icc a b ∩ Ioo y.1 x.1) (measurableSet_Icc.inter measurableSet_Ioo)
  rw [hint] at he
  simpa only [← inter_assoc, inter_self] using he

end MeasureTheory
