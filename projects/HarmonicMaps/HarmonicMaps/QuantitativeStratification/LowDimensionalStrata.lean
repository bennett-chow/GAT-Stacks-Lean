/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Strata

/-!
# Low-dimensional proper-rank strata are empty
-/

section

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi

/-- In dimension at most one, every interior point has actual full-rank
quantitative symmetry below any requested positive upper scale. -/
theorem exists_full_rank_symmetric_scale_of_dimension_le_one
    {d n : ℕ} (hd : d ≤ 1) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (hball : ball x ρ ⊆ Ω) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ IsQuantitativelySymmetric hu d ε x r := by
  let r : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
  have hr (i : ℕ) : 0 < r i := by dsimp only [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hscore := tendsto_weakSymmetryEnergy_of_dimension_le_one hd hu
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) x hρ hball hr hlim
  have hsmall : ∀ᶠ i in atTop, r i < min R ρ :=
    (tendsto_order.mp hlim).2 (min R ρ) (lt_min hR hρ)
  obtain ⟨i, hi, hsi⟩ := (hsmall.and ((tendsto_order.mp hscore).2 ε hε)).exists
  refine ⟨r i, hr i, (lt_min_iff.mp hi).1, hr i,
    (ball_subset_ball (lt_min_iff.mp hi).2.le).trans hball, ⊤, ?_, hsi⟩
  simp only [finrank_top, finrank_euclideanSpace_fin]

/-- For positive tolerance, the actual all-positive-scale proper-rank failure
stratum is empty in dimensions zero and one. The query points must be interior. -/
theorem quantitativeStratum_eq_empty_of_dimension_le_one
    {d n k : ℕ} (hd : d ≤ 1) (hk : k < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ x ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) : quantitativeStratum hu A k ε = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ρ, hρ, hball⟩ := hA x hx.1
  obtain ⟨r, hr, hr1, hsym⟩ :=
    exists_full_rank_symmetric_scale_of_dimension_le_one hd hu x hρ hball hε zero_lt_one
  have hkd : k + 1 = d := by omega
  exact hx.2 r hr hr1 (hkd.symm ▸ hsym)

/-- The actual proper-rank classical stratum is empty in dimensions at most
one, using the original-map stratum identity and genuine small-scale symmetry. -/
theorem IsDomainStationary.classicalStratum_eq_empty_of_dimension_le_one
    {d n k : ℕ} (hd : d ≤ 1) (hk : k < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (hstat : IsDomainStationary hu) (hΩ : IsOpen Ω)
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ x ∈ A, ∃ ρ : ℝ, 0 < ρ ∧ ball x ρ ⊆ Ω)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (hKb : Bornology.IsBounded K)
    (himage : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    classicalStratum u A k = ∅ := by
  rw [classicalStratum_eq_iUnion_quantitativeStratum hstat hΩ A hA hK hKb himage k]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ε, hxε⟩ := mem_iUnion.mp hx
  obtain ⟨hε, hxq⟩ := mem_iUnion.mp hxε
  rw [quantitativeStratum_eq_empty_of_dimension_le_one hd hk hu A hA hε] at hxq
  exact hxq

end DeGiorgi
end

end
