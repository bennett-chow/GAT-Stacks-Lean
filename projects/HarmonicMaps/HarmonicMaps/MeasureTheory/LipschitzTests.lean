/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.CompactSupportApproximation

/-!
# Extending finite-measure identities from Lipschitz to continuous tests

Bounded support-preserving smooth approximation is valid against arbitrary finite
measures. In particular, it does not discard a singular or concentrated part.
-/
open Filter Set
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ContDiff NNReal Topology
noncomputable section
namespace MeasureTheory

private theorem tendsto_integral_comp_of_bound
    {d : ℕ} {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ} [IsFiniteMeasure ρ]
    {q : γ → EuclideanSpace ℝ (Fin d)} (hq : AEMeasurable q ρ)
    {ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℝ} (hc : ∀ k, Continuous (ψ k)) (hB : ∀ k x, ‖ψ k x‖ ≤ B)
    (hl : ∀ x, Tendsto (fun k => ψ k x) atTop (𝓝 (φ x))) :
    Tendsto (fun k => ∫ x, ψ k (q x) ∂ρ) atTop (𝓝 (∫ x, φ (q x) ∂ρ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => B)
  · intro k
    exact ((hc k).measurable.comp_aemeasurable hq).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    exact Eventually.of_forall fun x => hB k (q x)
  · exact Eventually.of_forall fun x => hl (q x)

/-- An identity tested by all compactly supported Lipschitz functions on an open set
extends to all compactly supported continuous functions there. The maps being tested
need only be a.e. measurable, and the two finite measures may be singular. -/
theorem integral_comp_eq_mul_integral_comp_of_lipschitz_tests
    {d : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → EuclideanSpace ℝ (Fin d)} {g : β → EuclideanSpace ℝ (Fin d)}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) (c : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (h : ∀ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (C : ℝ≥0), LipschitzWith C ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∫ x, ψ (f x) ∂μ) = c * ∫ x, ψ (g x) ∂ν)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    (∫ x, φ (f x) ∂μ) = c * ∫ x, φ (g x) ∂ν := by
  obtain ⟨K, B, ψ, hK, hKU, hψ, hlim⟩ :=
    hφ.exists_bounded_smooth_approx_of_hasCompactSupport hφc hU hφU
  have heq (k : ℕ) : (∫ x, ψ k (f x) ∂μ) = c * ∫ x, ψ k (g x) ∂ν := by
    have hc : HasCompactSupport (ψ k) := hK.of_isClosed_subset isClosed_closure (hψ k).2.1
    obtain ⟨C, hC⟩ :=
      exists_lipschitzWith_of_locallyLipschitz_hasCompactSupport
          ((hψ k).1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz hc
    exact h (ψ k) C hC hc ((hψ k).2.1.trans hKU)
  have hf_lim := tendsto_integral_comp_of_bound hf
    (fun k => (hψ k).1.continuous) (fun k x => (hψ k).2.2 x) hlim
  have hg_lim := tendsto_integral_comp_of_bound hg
    (fun k => (hψ k).1.continuous) (fun k x => (hψ k).2.2 x) hlim
  exact tendsto_nhds_unique hf_lim ((hg_lim.const_mul c).congr (fun k => (heq k).symm))
end MeasureTheory
