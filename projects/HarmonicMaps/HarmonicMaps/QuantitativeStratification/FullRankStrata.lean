/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Strata
import HarmonicMaps.QuantitativeStratification.CommonTangentPlane

/-!
# The ambient-rank boundary of the literal strata
-/

section

open Set Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- No actual symmetry score can be witnessed by a plane above ambient rank. -/
theorem not_isQuantitativelySymmetric_of_dimension_lt
    {Ω : Set E} {u : E → T} (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {q : ℕ} (hq : d < q) (ε : ℝ) (x : E) (r : ℝ) :
    ¬ IsQuantitativelySymmetric hu q ε x r := by
  rintro ⟨_, _, P, hP, _⟩
  have hdim := P.finrank_le
  rw [finrank_euclideanSpace_fin, hP] at hdim
  omega

/-- No pair has a symmetry plane above ambient rank, independently of how
its representative or measure symmetries are expressed. -/
theorem not_isSymmetricPair_of_dimension_lt
    {q : ℕ} (hq : d < q) (v : E → T) (ν : Measure E) :
    ¬ IsSymmetricPair q v ν := by
  rintro ⟨P, hP, _⟩
  have hdim := P.finrank_le
  rw [finrank_euclideanSpace_fin, hP] at hdim
  omega

/-- At and above ambient rank the finite-scale failure set is the entire
literal query set, including every cutoff and tolerance endpoint. -/
theorem quantitativeStratumAtScale_eq_of_dimension_le
    {Ω : Set E} {u : E → T} (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set E) {k : ℕ} (hk : d ≤ k) (ε r : ℝ) :
    quantitativeStratumAtScale hu A k ε r = A := by
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx, fun s _hs _hs1 _hrs =>
      not_isQuantitativelySymmetric_of_dimension_lt hu (by omega) ε x s⟩

/-- At and above ambient rank the all-positive-scale failure set is the
entire query set. No small-scale existence argument is involved. -/
theorem quantitativeStratum_eq_of_dimension_le
    {Ω : Set E} {u : E → T} (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set E) {k : ℕ} (hk : d ≤ k) (ε : ℝ) :
    quantitativeStratum hu A k ε = A := by
  rw [← quantitativeStratumAtScale_zero hu A k ε]
  exact quantitativeStratumAtScale_eq_of_dimension_le hu A hk ε 0

/-- The actual classical stratum also saturates at ambient rank, with the
original map and query set unchanged. -/
theorem classicalStratum_eq_of_dimension_le
    (u : E → T) (A : Set E) {k : ℕ} (hk : d ≤ k) :
    classicalStratum u A k = A := by
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx, fun v ν _hpair =>
      not_isSymmetricPair_of_dimension_lt (by omega) v ν⟩

/-- Almost every interior point of the actual stationary map has full-plane
symmetry for EVERY specified tangent pair. The identity chart supplies the
geometric input; no target compactness or new pair construction is assumed. -/
theorem IsDomainStationary.ae_isSymmetricPairOn_top_of_isTangentPairAt
    {Ω : Set E} {u : E → T} {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (d : ℝ) : Measure E), x ∈ Ω →
      ∀ (v : E → T) (ν : Measure E), IsTangentPairAt u x v ν →
        IsSymmetricPairOn (⊤ : Submodule ℝ E) v ν := by
  let f : ℕ → E → E := fun _ x => x
  have hf : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (f i) :=
    fun _ => ⟨1, LipschitzWith.id⟩
  have hcover : (Measure.hausdorffMeasure (d : ℝ) : Measure E)
      (Ω \ ⋃ i, range (f i)) = 0 := by
    have hrange : (⋃ i, range (f i)) = (univ : Set E) := by
      simp only [f, range_id', iUnion_const]
    rw [hrange, sdiff_univ, measure_empty]
  have hall := hstat.ae_exists_common_tangent_plane_on_open_of_lipschitz_cover
    hd hΩ hΩb (Subset.rfl : Ω ⊆ Ω) f hf hcover
  filter_upwards [hall] with x hx
  intro hxΩ
  obtain ⟨P, hP, _hdecay, hpair⟩ := hx hxΩ
  have htop : P = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa only [finrank_euclideanSpace_fin] using hP)
  simpa only [htop] using hpair

/-- At ambient rank the common plane is uniquely the whole source space.
This includes the full literal classical stratum and requires no compact
constraint on the target values. -/
theorem IsDomainStationary.ae_exists_unique_fullRank_common_tangent_plane_on_open
    {Ω : Set E} {u : E → T} {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∀ᵐ x ∂(Measure.hausdorffMeasure (d : ℝ) : Measure E),
      x ∈ classicalStratum u Ω d →
        ∃! P : Submodule ℝ E, Module.finrank ℝ P = d ∧
          ∀ (v : E → T) (ν : Measure E), IsTangentPairAt u x v ν →
            IsSymmetricPairOn P v ν := by
  filter_upwards [hstat.ae_isSymmetricPairOn_top_of_isTangentPairAt hd hΩ hΩb] with x hx
  intro hxS
  refine ⟨⊤, ⟨by simp only [finrank_top, finrank_euclideanSpace_fin], hx hxS.1⟩, ?_⟩
  intro P hP
  exact Submodule.eq_top_of_finrank_eq (by
    simpa only [finrank_euclideanSpace_fin] using hP.1)

end DeGiorgi
end

end
