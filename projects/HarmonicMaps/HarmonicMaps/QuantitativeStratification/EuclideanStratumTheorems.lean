/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.StratumRectifiability
import HarmonicMaps.QuantitativeStratification.FiniteCutoffPacking
import HarmonicMaps.QuantitativeStratification.StratumCommonPlane
import HarmonicMaps.QuantitativeStratification.CommonTangentPlane
import HarmonicMaps.QuantitativeStratification.FullRankStratumSize

import HarmonicMaps.QuantitativeStratification.LowDimensionalCommonPlane

/-!
# The Euclidean proper-rank stratum headline conclusions
-/

section

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi

/-- The three quantitative-stratification clauses on the actual B2 source/B1
query, in proper rank, with one constant depending only on dimension, energy
budget and positive tolerance. Symmetry concerns every literal tangent pair. -/
theorem exists_uniform_quantitative_stratum_structure_ball_two
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball o 2)),
      IsDomainStationary hu → (∫ x in ball o 2, weakEnergyDensity hu x) ≤ Λ →
      ∀ {K : Set (EuclideanSpace ℝ (Fin n))}, IsClosed K → Bornology.IsBounded K →
      (∀ᵐ x ∂volume.restrict (ball o 2), u x ∈ K) → ∀ k : ℕ, k < d →
      ((Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (quantitativeStratum hu (ball o 1) k ε) ≤ ENNReal.ofReal C) ∧
      (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
        (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (quantitativeStratum hu (ball o 1) k ε \ ⋃ j, range (f j)) = 0) ∧
      (∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d))),
        x ∈ quantitativeStratum hu (ball o 1) k ε →
          ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
            ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
              (ν : Measure (EuclideanSpace ℝ (Fin d))),
              IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν) ∧
      (∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (r : I → ℝ),
        (∀ i, 0 < r i ∧ r i < 1) →
        (∀ i, x i ∈ quantitativeStratumAtScale hu (ball o 1) k ε (r i)) →
        Pairwise (fun i j => Disjoint (ball (x i) (C * r i)) (ball (x j) (C * r j))) →
          ∑' i, ENNReal.ofReal (r i) ^ k ≤ ENNReal.ofReal C) ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        volume (thickening r (quantitativeStratum hu (ball o 1) k ε)) ≤
          volume (thickening r (quantitativeStratumAtScale hu (ball o 1) k ε r)) ∧
        volume (thickening r (quantitativeStratumAtScale hu (ball o 1) k ε r)) ≤
          ENNReal.ofReal C * ENNReal.ofReal r ^ (d - k) := by
  obtain ⟨C₁, _hC₁, hmass⟩ :=
    exists_uniform_hausdorff_mass_lipschitz_cover_of_quantitativeStratum_ball_two d hd hΛ hε
  obtain ⟨C₂, hC₂, hpack⟩ :=
    exists_uniform_packing_of_quantitativeStratumAtScale_ball_two d hd hΛ hε
  obtain ⟨C₃, _hC₃, hvol⟩ :=
    exists_uniform_minkowski_volume_of_quantitativeStratumAtScale_ball_two d hd hΛ hε
  let C := max C₁ (max C₂ C₃)
  have h₁ : C₁ ≤ C := le_max_left _ _
  have h₂ : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC₂.trans h₂, ?_⟩
  intro n o u hu hstat henergy K hK hKb himage k hk
  obtain ⟨hm, f, hf, hcover⟩ := hmass o hu hstat henergy k hk
  refine ⟨hm.trans (ENNReal.ofReal_le_ofReal h₁), ⟨f, hf, hcover⟩,
    hstat.ae_exists_unique_common_tangent_plane_quantitativeStratum_of_proper_rank
      hk hε hK hKb himage, ?_, ?_⟩
  · intro I x r hr hx hdisj
    have hsmall (i : I) : ball (x i) (C₂ * r i) ⊆ ball (x i) (C * r i) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right h₂ (hr i).1.le)
    exact (hpack o hu hstat henergy k hk x r hr hx
      (fun i j hij => (hdisj hij).mono (hsmall i) (hsmall j))).trans
        (ENNReal.ofReal_le_ofReal h₂)
  · intro r hr hr1
    obtain ⟨hinc, hbound⟩ := hvol o hu hstat henergy k hk r hr hr1
    exact ⟨hinc, hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₃) _)⟩

/-- The actual whole-open classical stratum is countably rectifiable and has a
unique plane for every actual tangent pair almost everywhere, in proper rank. -/
theorem IsDomainStationary.classicalStratum_structure_on_open
    {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hk : k < d) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
        (classicalStratum u Ω k \ ⋃ j, range (f j)) = 0) ∧
    (∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ classicalStratum u Ω k →
        ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin d))),
            IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν) := by
  exact ⟨hstat.exists_lipschitz_cover_classicalStratum_on_open hΩ hk hK hKb himage,
    hstat.ae_exists_unique_common_tangent_plane_classicalStratum_on_open_of_proper_rank
      hΩ hΩb hk hK hKb himage⟩

end DeGiorgi
end

end

section
/-!
# The Euclidean quantitative and classical conclusions in every admissible rank
-/

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi

/-- All three quantitative-stratification clauses on the actual B2 source/B1
query, including ambient rank, with one constant before all map and rank data.
The common plane symmetrizes every specified literal tangent pair. -/
theorem exists_uniform_quantitative_stratum_structure_ball_two_all_ranks_of_dimension_pos
    (d : ℕ) (hd : 0 < d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball o 2)),
      IsDomainStationary hu → (∫ x in ball o 2, weakEnergyDensity hu x) ≤ Λ →
      ∀ {K : Set (EuclideanSpace ℝ (Fin n))}, IsClosed K → Bornology.IsBounded K →
      (∀ᵐ x ∂volume.restrict (ball o 2), u x ∈ K) → ∀ k : ℕ, k ≤ d →
      ((Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (quantitativeStratum hu (ball o 1) k ε) ≤ ENNReal.ofReal C) ∧
      (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
        (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (quantitativeStratum hu (ball o 1) k ε \ ⋃ j, range (f j)) = 0) ∧
      (∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d))),
        x ∈ quantitativeStratum hu (ball o 1) k ε →
          ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
            ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
              (ν : Measure (EuclideanSpace ℝ (Fin d))),
              IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν) ∧
      (∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (r : I → ℝ),
        (∀ i, 0 < r i ∧ r i < 1) →
        (∀ i, x i ∈ quantitativeStratumAtScale hu (ball o 1) k ε (r i)) →
        Pairwise (fun i j => Disjoint (ball (x i) (C * r i)) (ball (x j) (C * r j))) →
          ∑' i, ENNReal.ofReal (r i) ^ k ≤ ENNReal.ofReal C) ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        volume (thickening r (quantitativeStratum hu (ball o 1) k ε)) ≤
          volume (thickening r (quantitativeStratumAtScale hu (ball o 1) k ε r)) ∧
        volume (thickening r (quantitativeStratumAtScale hu (ball o 1) k ε r)) ≤
          ENNReal.ofReal C * ENNReal.ofReal r ^ (d - k) := by
  obtain ⟨Cproper, hCproper, hproper⟩ :=
    exists_uniform_quantitative_stratum_structure_ball_two d hd hΛ hε
  obtain ⟨Cfull, _hCfull, hfull⟩ :=
    exists_uniform_fullRank_quantitative_stratum_size_ball_two d
  let C := max Cproper Cfull
  have hpC : Cproper ≤ C := le_max_left _ _
  have hfC : Cfull ≤ C := le_max_right _ _
  refine ⟨C, hCproper.trans hpC, ?_⟩
  intro n o u hu hstat henergy K hK hKb himage k hk
  rcases lt_or_eq_of_le hk with hk | rfl
  · obtain ⟨hmass, hcover, hplanes, hpack, hvol⟩ :=
      hproper o hu hstat henergy hK hKb himage k hk
    refine ⟨hmass.trans (ENNReal.ofReal_le_ofReal hpC), hcover, hplanes, ?_, ?_⟩
    · intro I x r hr hx hdisj
      have hsmall (i : I) : ball (x i) (Cproper * r i) ⊆ ball (x i) (C * r i) :=
        ball_subset_ball (mul_le_mul_of_nonneg_right hpC (hr i).1.le)
      exact (hpack x r hr hx
        (fun i j hij => (hdisj hij).mono (hsmall i) (hsmall j))).trans
          (ENNReal.ofReal_le_ofReal hpC)
    · intro r hr hr1
      obtain ⟨hinc, hbound⟩ := hvol r hr hr1
      exact ⟨hinc, hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hpC) _)⟩
  · obtain ⟨hmass, hcover, hpack, hvol⟩ := hfull o hu ε
    have hplanes := hstat.ae_exists_unique_fullRank_common_tangent_plane_on_open_of_dimension_pos
      hd isOpen_ball isBounded_ball
    refine ⟨hmass.trans (ENNReal.ofReal_le_ofReal hfC), hcover, ?_, ?_, ?_⟩
    · filter_upwards [hplanes] with x hx
      intro hxS
      apply hx
      rw [classicalStratum_eq_of_dimension_le u (ball o 2) (le_refl _)]
      exact ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hxS.1
    · intro I x r hr hx hdisj
      have hsmall (i : I) : ball (x i) (Cfull * r i) ⊆ ball (x i) (C * r i) :=
        ball_subset_ball (mul_le_mul_of_nonneg_right hfC (hr i).1.le)
      exact (hpack x r hr hx
        (fun i j hij => (hdisj hij).mono (hsmall i) (hsmall j))).trans
          (ENNReal.ofReal_le_ofReal hfC)
    · intro r hr hr1
      obtain ⟨hinc, hbound⟩ := hvol r hr hr1
      exact ⟨hinc, hbound.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hfC) _)⟩

/-- The existing dimension-at-least-two API, specialized from the
positive-dimensional theorem. -/
theorem exists_uniform_quantitative_stratum_structure_ball_two_all_ranks
    (d : ℕ) (hd : 2 ≤ d) {Λ ε : ℝ} (hΛ : 0 ≤ Λ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ} (o : EuclideanSpace ℝ (Fin d))
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) (ball o 2)),
      IsDomainStationary hu → (∫ x in ball o 2, weakEnergyDensity hu x) ≤ Λ →
      ∀ {K : Set (EuclideanSpace ℝ (Fin n))}, IsClosed K → Bornology.IsBounded K →
      (∀ᵐ x ∂volume.restrict (ball o 2), u x ∈ K) → ∀ k : ℕ, k ≤ d →
      ((Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (quantitativeStratum hu (ball o 1) k ε) ≤ ENNReal.ofReal C) ∧
      (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
        (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
        (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
          (quantitativeStratum hu (ball o 1) k ε \ ⋃ j, range (f j)) = 0) ∧
      (∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d))),
        x ∈ quantitativeStratum hu (ball o 1) k ε →
          ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
            ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
              (ν : Measure (EuclideanSpace ℝ (Fin d))),
              IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν) ∧
      (∀ {I : Type} (x : I → EuclideanSpace ℝ (Fin d)) (r : I → ℝ),
        (∀ i, 0 < r i ∧ r i < 1) →
        (∀ i, x i ∈ quantitativeStratumAtScale hu (ball o 1) k ε (r i)) →
        Pairwise (fun i j => Disjoint (ball (x i) (C * r i)) (ball (x j) (C * r j))) →
          ∑' i, ENNReal.ofReal (r i) ^ k ≤ ENNReal.ofReal C) ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        volume (thickening r (quantitativeStratum hu (ball o 1) k ε)) ≤
          volume (thickening r (quantitativeStratumAtScale hu (ball o 1) k ε r)) ∧
        volume (thickening r (quantitativeStratumAtScale hu (ball o 1) k ε r)) ≤
          ENNReal.ofReal C * ENNReal.ofReal r ^ (d - k) := by
  exact exists_uniform_quantitative_stratum_structure_ball_two_all_ranks_of_dimension_pos
    d (by omega) hΛ hε

/-- The actual whole bounded-open classical stratum is countably rectifiable
and has one unique plane for every literal tangent pair almost everywhere,
for every rank at most the source dimension. -/
theorem IsDomainStationary.classicalStratum_structure_on_open_all_ranks_of_dimension_pos
    {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 0 < d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hk : k ≤ d) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
        (classicalStratum u Ω k \ ⋃ j, range (f j)) = 0) ∧
    (∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ classicalStratum u Ω k →
        ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin d))),
            IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν) := by
  rcases lt_or_eq_of_le hk with hk | rfl
  · exact hstat.classicalStratum_structure_on_open hΩ hΩb hk hK hKb himage
  · refine ⟨?_, hstat.ae_exists_unique_fullRank_common_tangent_plane_on_open_of_dimension_pos
      hd hΩ hΩb⟩
    refine ⟨fun _ x => x, fun _ => ⟨1, LipschitzWith.id⟩, ?_⟩
    simp only [range_id', iUnion_const, sdiff_univ, measure_empty]

/-- The existing higher-dimensional classical API, with its exact original inputs. -/
theorem IsDomainStationary.classicalStratum_structure_on_open_all_ranks
    {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 2 ≤ d) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hk : k ≤ d) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d),
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d)))
        (classicalStratum u Ω k \ ⋃ j, range (f j)) = 0) ∧
    (∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) : Measure (EuclideanSpace ℝ (Fin d))),
      x ∈ classicalStratum u Ω k →
        ∃! P : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ P = k ∧
          ∀ (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
            (ν : Measure (EuclideanSpace ℝ (Fin d))),
            IsTangentPairAt u x v ν → IsSymmetricPairOn P v ν) := by
  exact hstat.classicalStratum_structure_on_open_all_ranks_of_dimension_pos
    (by omega) hΩ hΩb hk hK hKb himage

end DeGiorgi
end

end

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- The existing whole-source classical theorem, with the original target
retained explicitly in the simultaneous representative of every tangent pair.
The unique plane is still chosen before all tangent pairs. -/
theorem IsDomainStationary.classicalStratum_structure_with_target_representatives
    {Ω : Set E} {u : E → T}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hd : 0 < d)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {k : ℕ} (hk : k ≤ d)
    {K : Set T} (hK : IsClosed K) (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    (∃ f : ℕ → EuclideanSpace ℝ (Fin k) → E,
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (f j)) ∧
      (Measure.hausdorffMeasure (k : ℝ) : Measure E)
        (classicalStratum u Ω k \ ⋃ j, range (f j)) = 0) ∧
    (∀ᵐ x ∂(Measure.hausdorffMeasure (k : ℝ) : Measure E),
      x ∈ classicalStratum u Ω k →
        ∃! P : Submodule ℝ E, Module.finrank ℝ P = k ∧
          ∀ (v : E → T) (ν : Measure E), IsTangentPairAt u x v ν →
            IsSymmetricPairOn P v ν ∧
            ∃ w : E → T, w =ᵐ[volume] v ∧ (∀ y, w y ∈ K) ∧
              (∀ t : ℝ, 0 < t → ∀ y, w (t • y) = w y) ∧
              ∀ a ∈ P, ∀ y, w (y + a) = w y) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨hrect, hplanes⟩ :=
    hstat.classicalStratum_structure_on_open_all_ranks_of_dimension_pos
      hd hΩ hΩb hk hK hKb himage
  refine ⟨hrect, ?_⟩
  filter_upwards [hplanes] with x hx
  intro hxS
  obtain ⟨P, ⟨hPk, hP⟩, huniq⟩ := hx hxS
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ x hxS.1
  refine ⟨P, ⟨hPk, ?_⟩, ?_⟩
  · intro v ν hv
    have hs := hP v ν hv
    exact ⟨hs, hs.exists_representative_mem hv.aemeasurable
      (hv.ae_mem_closed hρ hball hK himage)⟩
  · intro Q hQ
    exact huniq Q ⟨hQ.1, fun v ν hv => (hQ.2 v ν hv).1⟩


end DeGiorgi
end
