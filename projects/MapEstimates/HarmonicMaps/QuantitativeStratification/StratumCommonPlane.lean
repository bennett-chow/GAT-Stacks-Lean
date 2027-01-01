/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.StratumRectifiability
import HarmonicMaps.QuantitativeStratification.Strata
import HarmonicMaps.QuantitativeStratification.CommonTangentPlane
import HarmonicMaps.Analysis.Sobolev.TangentPairExistence

import HarmonicMaps.QuantitativeStratification.LowDimensionalStrata

/-!
# Unique common planes on the actual quantitative stratum

Assemble after the actual common-plane existence and tangent-pair existence
candidates. The actual mass and Lipschitz cover are derived from stationarity.
Compact target control supplies one actual pair for uniqueness, rather than
allowing an empty family of pairs to make the universal property vacuous.
-/

section

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- At almost every point of the actual all-scale quantitative stratum of
an original B2 stationary map, one unique rank-k plane symmetrizes EVERY
literal tangent pair. No rectifiable cover, density frame, uniform energy
drops, or common plane is supplied as a premise. -/
theorem IsDomainStationary.ae_exists_unique_common_tangent_plane_quantitativeStratum
    {d n k : ℕ} (hd : 2 ≤ d) {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball o 2)}
    (hstat : IsDomainStationary hu) (hk : k < d) {ε : ℝ} (hε : 0 < ε)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict (ball o 2), u x ∈ K) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ quantitativeStratum hu (ball o 1) k ε →
        ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
          Module.finrank ℝ P = k ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin d))),
            IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  classical
  let : NeZero d := ⟨by omega⟩
  let Λ := ∫ z in ball o 2, weakEnergyDensity hu z
  have hΛ : 0 ≤ Λ := integral_nonneg (weakEnergyDensity_nonneg hu)
  obtain ⟨C, _hC, hbound⟩ :=
    exists_uniform_hausdorff_mass_lipschitz_cover_of_quantitativeStratum_ball_two
      d (by omega) hΛ hε
  obtain ⟨hmass, f, hf, hcover⟩ := hbound o hu hstat (le_refl Λ) k hk
  have hsource (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ ball o 1) :
      ball x 1 ⊆ ball o 2 := by
    intro y hy
    have hxo : dist x o < 1 := hx
    have hyx : dist y x < 1 := hy
    exact lt_of_le_of_lt (dist_triangle y x o) (by linarith)
  have hplanes := hstat.ae_exists_common_tangent_plane_of_lipschitz_cover
    hd isOpen_ball isBounded_ball measurableSet_ball zero_lt_one hsource
    (fun x hx => hx.1 : quantitativeStratum hu (ball o 1) k ε ⊆ ball o 1)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmass) f hf hcover
  filter_upwards [hplanes] with x hx
  intro hxS
  obtain ⟨P, hPk, _hdecay, hP⟩ := hx hxS
  have hxclassical : x ∈ classicalStratum u (ball o 1) k :=
    quantitativeStratum_subset_classicalStratum hstat measurableSet_ball (ball o 1)
      (fun y hy => ⟨1, zero_lt_one, hsource y hy⟩) k hε hxS
  obtain ⟨v, ν, _hvK, hpair⟩ := hstat.exists_tangent_pair
    measurableSet_ball x zero_lt_one (hsource x hxS.1) hK hKb himage
  refine ⟨P, ⟨hPk, hP⟩, ?_⟩
  intro Q hQ
  exact hpair.eq_symmetry_planes_of_mem_classicalStratum hxclassical hQ.1 hPk
    (hQ.2 v ν hpair) (hP v ν hpair)

/-- The classical stratum on the original B2 source, restricted to the B1
query window, inherits a unique plane for every actual tangent pair through
the literal countable quantitative-stratum identity. -/
theorem IsDomainStationary.ae_exists_unique_common_tangent_plane_classicalStratum_inter_unitBall
    {d n k : ℕ} (hd : 2 ≤ d) {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball o 2)}
    (hstat : IsDomainStationary hu) (hk : k < d)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict (ball o 2), u x ∈ K) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ classicalStratum u (ball o 2) k ∩ ball o 1 →
        ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
          Module.finrank ℝ P = k ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin d))),
            IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  have hall := ae_all_iff.mpr fun j : ℕ =>
    hstat.ae_exists_unique_common_tangent_plane_quantitativeStratum hd hk
      (by positivity : 0 < 1 / ((j : ℝ) + 1)) hK hKb himage
  filter_upwards [hall] with x hx
  intro hxS
  rw [classicalStratum_inter_unitBall_eq_iUnion_quantitativeStratum
    o hstat hK hKb himage k] at hxS
  obtain ⟨j, hj⟩ := mem_iUnion.mp hxS
  exact hx j hj

end DeGiorgi
end

end

section
/-!
# Unique common planes on the whole bounded open classical stratum
-/

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- On the whole bounded open source, almost every point of the actual
proper-rank classical stratum has one unique rank-k plane symmetrizing EVERY
specified literal tangent pair. Actual rectifiability and pair existence are
derived from the stationary map and its fixed closed bounded target. -/
theorem IsDomainStationary.ae_exists_unique_common_tangent_plane_classicalStratum_on_open
    {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hk : k < d)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))), x ∈ classicalStratum u Ω k →
      ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
        ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
          (ν : Measure (EuclideanSpace ℝ (Fin d))),
          IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  classical
  let : NeZero d := ⟨by omega⟩
  obtain ⟨f, hf, hcover⟩ :=
    hstat.exists_lipschitz_cover_classicalStratum_on_open hΩ hk hK hKb himage
  have hplanes := hstat.ae_exists_common_tangent_plane_on_open_of_lipschitz_cover
    hd hΩ hΩb (fun x hx => hx.1 : classicalStratum u Ω k ⊆ Ω) f hf hcover
  filter_upwards [hplanes] with x hx
  intro hxS
  obtain ⟨P, hPk, _hdecay, hP⟩ := hx hxS
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ x hxS.1
  obtain ⟨v, ν, _hvK, hpair⟩ := hstat.exists_tangent_pair
    hΩ.measurableSet x hρ hball hK hKb himage
  refine ⟨P, ⟨hPk, hP⟩, ?_⟩
  intro Q hQ
  exact hpair.eq_symmetry_planes_of_mem_classicalStratum hxS hQ.1 hPk
    (hQ.2 v ν hpair) (hP v ν hpair)

end DeGiorgi
end

end

section
/-!
# Common planes in every proper-rank dimension
-/

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi
namespace IsDomainStationary

/-- The actual quantitative stratum has a unique common plane almost everywhere
in every proper-rank dimension; low dimensions have an empty failure stratum. -/
theorem ae_exists_unique_common_tangent_plane_quantitativeStratum_of_proper_rank
    {d n k : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball o 2)}
    (hstat : IsDomainStationary hu) (hk : k < d) {ε : ℝ} (hε : 0 < ε)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict (ball o 2), u x ∈ K) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ quantitativeStratum hu (ball o 1) k ε →
        ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
          Module.finrank ℝ P = k ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin d))),
            IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  by_cases hd : 2 ≤ d
  · exact hstat.ae_exists_unique_common_tangent_plane_quantitativeStratum
      hd hk hε hK hKb himage
  · have hA : ∀ x ∈ ball o 1, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ ball o 2 := by
      intro x hx
      refine ⟨1, zero_lt_one, ?_⟩
      intro y hy
      have hxo : dist x o < 1 := hx
      have hyx : dist y x < 1 := hy
      exact (dist_triangle y x o).trans_lt (by linarith only [hxo, hyx])
    have he := quantitativeStratum_eq_empty_of_dimension_le_one
      (by omega : d ≤ 1) hk hu (ball o 1) hA hε
    exact Eventually.of_forall fun x hx => False.elim (by
      simp only [he, mem_empty_iff_false] at hx)

/-- The whole bounded open classical stratum has a unique common plane almost
everywhere in every proper-rank dimension. -/
theorem ae_exists_unique_common_tangent_plane_classicalStratum_on_open_of_proper_rank
    {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hk : k < d)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))), x ∈ classicalStratum u Ω k →
      ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
        ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
          (ν : Measure (EuclideanSpace ℝ (Fin d))),
          IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  by_cases hd : 2 ≤ d
  · exact hstat.ae_exists_unique_common_tangent_plane_classicalStratum_on_open
      hd hΩ hΩb hk hK hKb himage
  · have hA : ∀ x ∈ Ω, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ Ω := by
      intro x hx
      exact Metric.isOpen_iff.mp hΩ x hx
    have he := hstat.classicalStratum_eq_empty_of_dimension_le_one
      (by omega : d ≤ 1) hk hΩ Ω hA hK hKb himage
    exact Eventually.of_forall fun x hx => False.elim (by
      simp only [he, mem_empty_iff_false] at hx)

/-- The B1 restriction of the original B2 classical stratum has the common-plane
conclusion in all proper-rank dimensions. -/
theorem ae_exists_unique_common_tangent_plane_classicalStratum_inter_unitBall_of_proper_rank
    {d n k : ℕ} {o : EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball o 2)}
    (hstat : IsDomainStationary hu) (hk : k < d)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict (ball o 2), u x ∈ K) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) :
      Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ classicalStratum u (ball o 2) k ∩ ball o 1 →
        ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
          Module.finrank ℝ P = k ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin d))),
            IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν := by
  have hall := hstat.ae_exists_unique_common_tangent_plane_classicalStratum_on_open_of_proper_rank
    isOpen_ball isBounded_ball hk hK hKb himage
  filter_upwards [hall] with x hx
  intro hxS
  exact hx hxS.1

end IsDomainStationary
end DeGiorgi
end

end
