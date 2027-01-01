/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DomainStationarity

import HarmonicMaps.Analysis.Sobolev.CoefficientStationarity

/-!
# Vanishing flat stress for actual coefficient-stationary sequences

Retain the same filter, actual Sobolev witnesses, varying sources and target
dimensions. Eventual local coefficient and derivative errors tending to zero,
with actual compact-support energy bounded, imply vanishing flat stress tests.
No limiting map or measure is substituted and no defect is canceled.

Source: Chow--Jiang--Naber, Chapter 3, sequence consequence following
`e:stationary_integrated`, V128. The book uses the fixed-source specialization.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual coefficient stationarity with locally vanishing coefficient and
coefficient-derivative errors gives vanishing flat stress on each compact
smooth test. Source containment and analytic hypotheses are needed only
eventually in the original filter. No limiting map or measure is substituted. -/
theorem tendsto_integral_flat_stress_of_coefficient_stationary
    {ι : Type*} {l : Filter ι}
    {source : ι → Set (EuclideanSpace ℝ (Fin d))} {targetDim : ι → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (source i))
    {A : ι → E → E →L[ℝ] E}
    (hopen : ∀ᶠ i in l, IsOpen (source i))
    (hA : ∀ᶠ i in l, ContDiffOn ℝ 1 (A i) (source i))
    (hstat : ∀ᶠ i in l, IsCoefficientDomainStationary (hus i) (A i))
    {X : E → E} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hsource : ∀ᶠ i in l, tsupport X ⊆ source i)
    {η ζ : ι → ℝ} (hη : ∀ i, 0 ≤ η i) (hζ : ∀ i, 0 ≤ ζ i)
    (hηlim : Tendsto η l (𝓝 0)) (hζlim : Tendsto ζ l (𝓝 0))
    (hclose : ∀ᶠ i in l, ∀ x ∈ tsupport X,
      ‖A i x - ContinuousLinearMap.id ℝ E‖ ≤ η i)
    (hDA : ∀ᶠ i in l, ∀ x ∈ tsupport X, ‖fderiv ℝ (A i) x‖ ≤ ζ i)
    {B : ℝ}
    (henergy : ∀ᶠ i in l, (∫ x in tsupport X, weakEnergyDensity (hus i) x) ≤ B) :
    Tendsto (fun i => ∫ x in source i, ∑ p : Fin d, ∑ q : Fin d,
      weakStressEnergy (hus i) x p q *
        (fderiv ℝ X x (EuclideanSpace.single p 1)) q) l (𝓝 0) := by
  obtain ⟨M₀, hM₀⟩ := hXc.isCompact.exists_bound_of_continuousOn
    hX.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hXc.isCompact.exists_bound_of_continuousOn
    (hX.continuous_fderiv (by simp)).continuousOn
  let C₀ : ℝ := max M₀ 0
  let C₁ : ℝ := max M₁ 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hXbound : ∀ x ∈ tsupport X, ‖X x‖ ≤ C₀ := fun x hx =>
    (hM₀ x hx).trans (le_max_left _ _)
  have hDXbound : ∀ x ∈ tsupport X, ‖fderiv ℝ X x‖ ≤ C₁ := fun x hx =>
    (hM₁ x hx).trans (le_max_left _ _)
  have hbound : ∀ᶠ i in l,
      ‖∫ x in source i, ∑ p : Fin d, ∑ q : Fin d,
        weakStressEnergy (hus i) x p q *
          (fderiv ℝ X x (EuclideanSpace.single p 1)) q‖ ≤
        (((d : ℝ) + 2) * η i * C₁ + ζ i * C₀) * B := by
    filter_upwards [hopen, hA, hstat, hsource, hclose, hDA, henergy] with
      i hΩi hAi hstati hXi hclosei hDAi hEi
    apply (hstati.norm_integral_flat_stress_le hΩi hAi hX hXc hXi
      (hη i) (hζ i) hclosei hDAi hXbound hDXbound).trans
    exact mul_le_mul_of_nonneg_left hEi
      (add_nonneg (mul_nonneg (mul_nonneg (by positivity) (hη i)) hC₁)
        (mul_nonneg (hζ i) hC₀))
  have hrate : Tendsto
      (fun i => (((d : ℝ) + 2) * η i * C₁ + ζ i * C₀) * B) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_add] using
      (((hηlim.const_mul ((d : ℝ) + 2)).mul_const C₁).add
        (hζlim.mul_const C₀)).mul_const B
  exact squeeze_zero_norm' hbound hrate

end DeGiorgi
end
