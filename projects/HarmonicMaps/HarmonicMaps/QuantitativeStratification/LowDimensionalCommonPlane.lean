/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.LowDimensionalTangentPairs
import HarmonicMaps.QuantitativeStratification.FullRankStrata

/-!
# Full-rank common planes in dimension one

Complement to the full-rank boundary theorem. The specified literal
one-dimensional tangent pair has zero defect and an almost-everywhere constant
map. The proof uses its own radii and local convergence data; it does not
extract or replace that pair. In dimension one this holds at every interior
point of an actual Sobolev map, without stationarity or a compact target.

The last two theorems combine this pointwise result with the existing
higher-dimensional almost-everywhere endpoints. Their old headers and bodies
remain unchanged.

Source: Chow--Jiang--Naber, Chapter4 `c:stationary:one_dimensional_tangent_pair`
and Chapter5 `t:main_classical_strat`, complete working book V121. The
low-dimensional energy proof is the production V111 theorem
`tangent_pair_eq_constant_of_dimension_one`.
-/

section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- Every specified one-dimensional tangent pair at an interior point has zero
same defect measure and an almost-everywhere constant same tangent map.
Stationarity and target compactness are not needed for this implication. -/
theorem IsTangentPairAt.eq_zero_and_ae_eq_const_of_dimension_one
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    {u v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω) {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (hpair : IsTangentPairAt u b v ν) :
    ν = 0 ∧ ∃ c : EuclideanSpace ℝ (Fin n), v =ᵐ[volume] (fun _ => c) := by
  obtain ⟨_, hνfin, r, hr, hlim, μ, _, hμfin, hlocal⟩ := hpair
  let := hνfin
  let := hμfin
  obtain ⟨_, hν, c, _, hvc⟩ := tangent_pair_eq_constant_of_dimension_one hu
    b hρ hball r hr hlim (μ := μ) (ν := ν)
    (fun j => by
      obtain ⟨N, hv, htail, _, hweak, henergy⟩ := hlocal j
      exact ⟨N, hv, htail, hweak, henergy⟩)
    (K := univ) (Eventually.of_forall fun _ => mem_univ _)
  exact ⟨hν, c, hvc⟩

/-- The whole source line is a symmetry plane for the specified actual pair.
The constant representative realizes every translation and dilation at once. -/
theorem IsTangentPairAt.isSymmetricPairOn_top_of_dimension_one
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    {u v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω) {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (hpair : IsTangentPairAt u b v ν) :
    IsSymmetricPairOn (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) v ν := by
  obtain ⟨hν, c, hvc⟩ := hpair.eq_zero_and_ae_eq_const_of_dimension_one hu b hρ hball
  rw [hν]
  refine ⟨inferInstance, (fun _ => c), hvc.symm,
    (fun _ _ _ => rfl), (fun _ _ _ => rfl), ?_, ?_⟩
  · intro φ hφ hφc t ht
    simp only [integral_zero_measure, mul_zero]
  · intro a ha φ hφ hφc
    simp only [integral_zero_measure]

/-- At every one-dimensional interior point the unique full-rank common
plane for all specified actual tangent pairs is the source line itself. -/
theorem exists_unique_fullRank_common_tangent_plane_of_dimension_one
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    {u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b : EuclideanSpace ℝ (Fin 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball b ρ ⊆ Ω) :
    ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin 1)), Module.finrank ℝ P = 1 ∧
      ∀ (v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin 1))), IsTangentPairAt u b v ν →
          IsSymmetricPairOn P v ν := by
  refine ⟨⊤, ⟨by simp only [finrank_top, finrank_euclideanSpace_fin], ?_⟩, ?_⟩
  · intro v ν hpair
    exact hpair.isSymmetricPairOn_top_of_dimension_one hu b hρ hball
  · intro P hP
    exact Submodule.eq_top_of_finrank_eq (by
      simpa only [finrank_euclideanSpace_fin] using hP.1)

/-- Positive-dimensional sibling of the existing full-plane endpoint. The
one-dimensional branch holds pointwise; the higher-dimensional branch is the
existing almost-everywhere theorem on the same bounded open source. -/
theorem IsDomainStationary.ae_isSymmetricPairOn_top_of_isTangentPairAt_of_dimension_pos
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ Ω → ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
        (ν : Measure (EuclideanSpace ℝ (Fin d))), IsTangentPairAt u x v ν →
          IsSymmetricPairOn (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) v ν := by
  by_cases hd2 : 2 ≤ d
  · exact hstat.ae_isSymmetricPairOn_top_of_isTangentPairAt hd2 hΩ hΩb
  · have hd1 : d = 1 := by omega
    subst d
    apply Eventually.of_forall
    intro x hx v ν hpair
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    exact hpair.isSymmetricPairOn_top_of_dimension_one hu x hρ hball

/-- The ambient-rank common-plane endpoint in every positive source dimension.
This preserves the same literal classical stratum, map and all supplied pairs. -/
theorem IsDomainStationary.ae_exists_unique_fullRank_common_tangent_plane_on_open_of_dimension_pos
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (d : ℝ) : Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ classicalStratum u Ω d →
        ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = d ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin d))), IsTangentPairAt u x v ν →
              IsSymmetricPairOn P v ν := by
  filter_upwards [hstat.ae_isSymmetricPairOn_top_of_isTangentPairAt_of_dimension_pos
    hd hΩ hΩb] with x hx
  intro hxS
  refine ⟨⊤, ⟨by simp only [finrank_top, finrank_euclideanSpace_fin], hx hxS.1⟩, ?_⟩
  intro P hP
  exact Submodule.eq_top_of_finrank_eq (by
    simpa only [finrank_euclideanSpace_fin] using hP.1)

end DeGiorgi
end

end
