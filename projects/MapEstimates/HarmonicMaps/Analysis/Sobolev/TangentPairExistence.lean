/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.TangentCompactness
import HarmonicMaps.Analysis.Sobolev.TangentPairs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Existence of a literal tangent pair at an interior point

This is the natural existential consequence of the existing actual blow-up
compactness theorem, with the same limit map and defect. It is useful when
uniqueness of a common symmetry plane requires at least one actual pair.
-/

section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- Compact target control gives an actual tangent pair at every interior
point in positive source dimension. Its map class retains the target constraint. -/
theorem IsDomainStationary.exists_tangent_pair
    {d n : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    (b : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (ν : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ x ∂volume, v x ∈ K) ∧ IsTangentPairAt u b v ν := by
  let r : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by dsimp only [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s, v, μ, ν, hs, hvK, hmreg, hmfin, hnreg, hnfin, hlocal⟩ :=
    h.exists_tangent_energy_pair hΩ b hρ hball r hr hlim hK hKb himage
  refine ⟨v, ν, hvK, ?_⟩
  apply isTangentPairAt_of_strong_local_limits b (fun i => r (s i))
    (fun i => hr (s i)) (hlim.comp hs.tendsto_atTop) μ ν hmreg hmfin hnreg hnfin
  intro j
  obtain ⟨N, hv, htail, _, hL2, hweak, henergy⟩ := hlocal j
  exact ⟨N, hv, htail, hL2, hweak, henergy⟩

end DeGiorgi
end

end
