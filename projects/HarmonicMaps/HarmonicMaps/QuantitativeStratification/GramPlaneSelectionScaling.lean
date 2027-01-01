/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.GramPlaneSelection
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.Analysis.Sobolev.StationarityScaling
import HarmonicMaps.Analysis.Sobolev.EnergyScaling

/-!
# Exact affine scaling of map-selected Gram planes

One transport proof on the true inverse-image source retains tangential
minimality, strict score, normal anchor and normalized pointwise fit. The
radius-ten and same-ball applications are thin specializations.
Source: working2026-10-26-v81, Chapter7, scaled Gram-plane corollary.
-/

open Set Metric MeasureTheory Module
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}



/-- Exact affine transport of the arbitrary-outer-radius Gram selection.
The actual source contains `B_(5s)(a)` for the pointwise drop queries, while
outer symmetry may be at any radius `R*s` with `R ≥ 2`. Tangential minimality,
the STRICT score, normal anchor and normalized fit all concern the SAME plane.
The source used in the proof is the true affine inverse image of `Ω`. -/
theorem IsDomainStationary.exists_affine_gram_plane_of_outer_symmetry_at_scale
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    {a : E} {s : ℝ} (hs : 0 < s)
    (hball5 : ball a (5 * s) ⊆ Ω) {R : ℝ} (hR : 2 ≤ R)
    (houter : IsQuantitativelySymmetric hu k δ a (R * s))
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε a (2 * s))
    (hδ : 2 * (R / 2) ^ d * δ ≤ ε / 4) :
    ∃ (P : Submodule ℝ E) (z : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball a (2 * s), weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball a (2 * s), weakTangentialEnergyDensity hu Q y) ∧
      z - a ∈ Pᗮ ∧
      weakSymmetryEnergy hu P a (2 * s) < 7 * (R / 2) ^ d * δ ∧
      ‖z - a‖ ^ 2 ≤ s ^ 2 * (48 * ((k : ℝ) + 1) * (R / 2) ^ d * δ / ε) ∧
      ∀ x ∈ ball a s,
        (ε * volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
            (infDist x (AffineSubspace.mk' z P : Set E) ^ 2 / s ^ 2) ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu x (4 * s) -
              regularizedDirichletEnergy hu x s) := by
  classical
  let hv := fun j => (hu j).compAddSmul a hs.ne'
  let T : E → E := fun x => s⁻¹ • (x - a)
  have hΩb' : Bornology.IsBounded ((fun y => a + s • y) ⁻¹' Ω) := by
    have hbounded : Bornology.IsBounded (T '' closure Ω) :=
      (hΩb.isCompact_closure.image (show Continuous T by fun_prop)).isBounded
    apply hbounded.subset
    intro y hy
    refine ⟨a + s • y, subset_closure hy, ?_⟩
    simp only [T, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hpre5 : (fun y : E => a + s • y) ⁻¹' ball a (5 * s) = ball (0 : E) 5 := by
    simpa only [smul_zero, add_zero, mul_comm s] using preimage_add_smul_ball a 0 hs 5
  have hball5' : ball (0 : E) 5 ⊆ (fun y : E => a + s • y) ⁻¹' Ω := by
    rw [← hpre5]
    exact preimage_mono hball5
  have houter' : IsQuantitativelySymmetric hv k δ 0 R := by
    apply (isQuantitativelySymmetric_compAddSmul_iff hu k δ a 0 hs R).mpr
    simpa only [smul_zero, add_zero, mul_comm s] using houter
  have hn' : ¬ IsQuantitativelySymmetric hv (k + 1) ε 0 2 := by
    intro hh
    apply hn
    simpa only [smul_zero, add_zero, mul_comm s] using
      (isQuantitativelySymmetric_compAddSmul_iff hu (k + 1) ε a 0 hs 2).mp hh
  obtain ⟨P, z₀, hP, hmin, hz₀, hscore, hanchor, hfit⟩ :=
    (h.compAddSmul a hs.ne').exists_affine_gram_plane_of_outer_symmetry
      (hΩ.preimage (by fun_prop)) hΩb' hball5' hR hk hε houter' hn' hδ
  have hpre : (fun y : E => a + s • y) ⁻¹' ball a (2 * s) = ball (0 : E) 2 := by
    simpa only [smul_zero, add_zero, mul_comm s] using preimage_add_smul_ball a 0 hs 2
  have htangent (Q : Submodule ℝ E) :
      (∫ y in ball (0 : E) 2, weakTangentialEnergyDensity hv Q y) =
        (s ^ 2 * |(s ^ d)⁻¹|) *
          ∫ y in ball a (2 * s), weakTangentialEnergyDensity hu Q y := by
    simp only [hv, weakTangentialEnergyDensity_compAddSmul]
    rw [integral_const_mul, ← hpre,
      integral_comp_add_smul volume (weakTangentialEnergyDensity hu Q) a hs.ne',
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  have hJac : 0 < s ^ 2 * |(s ^ d)⁻¹| :=
    mul_pos (sq_pos_of_pos hs) (abs_pos.mpr (inv_ne_zero (pow_ne_zero d hs.ne')))
  have hmin' (Q : Submodule ℝ E) (hQ : finrank ℝ Q = k) :
      (∫ y in ball a (2 * s), weakTangentialEnergyDensity hu P y) ≤
        ∫ y in ball a (2 * s), weakTangentialEnergyDensity hu Q y := by
    have hm := hmin Q hQ
    rw [htangent P, htangent Q] at hm
    exact (mul_le_mul_iff_right₀ hJac).mp hm
  have hnormal : a + s • z₀ - a ∈ Pᗮ := by
    simpa only [add_sub_cancel_left] using Pᗮ.smul_mem s hz₀
  have hscore' : weakSymmetryEnergy hu P a (2 * s) < 7 * (R / 2) ^ d * δ := by
    rw [weakSymmetryEnergy_compAddSmul hu P a 0 hs 2] at hscore
    simpa only [smul_zero, add_zero, mul_comm s] using hscore
  have hanchor' : ‖a + s • z₀ - a‖ ^ 2 ≤
      s ^ 2 * (48 * ((k : ℝ) + 1) * (R / 2) ^ d * δ / ε) := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
    exact mul_le_mul_of_nonneg_left hanchor (sq_nonneg s)
  refine ⟨P, a + s • z₀, hP, hmin', hnormal, hscore', hanchor', ?_⟩
  intro x hx
  have hx' : T x ∈ ball (0 : E) 1 := by
    have hxs : ‖x - a‖ < s := by simpa only [mem_ball, dist_eq_norm] using hx
    change ‖T x - 0‖ < 1
    rw [sub_zero]
    dsimp only [T]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← div_eq_inv_mul,
      div_lt_iff₀ hs, one_mul]
    exact hxs
  have hsub : T x - z₀ = s⁻¹ • (x - (a + s • z₀)) := by
    calc
      T x - z₀ = s⁻¹ • (x - a) - s⁻¹ • (s • z₀) := by
        simp only [T, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      _ = s⁻¹ • ((x - a) - s • z₀) := (smul_sub _ _ _).symm
      _ = s⁻¹ • (x - (a + s • z₀)) := by congr 1; abel
  have hdist : infDist (T x) (AffineSubspace.mk' z₀ P : Set E) =
      infDist x (AffineSubspace.mk' (a + s • z₀) P : Set E) / s := by
    rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal,
      AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal,
      hsub, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      div_eq_inv_mul]
  have hdrop : regularizedDirichletEnergy hv (T x) 4 -
      regularizedDirichletEnergy hv (T x) 1 =
        regularizedDirichletEnergy hu x (4 * s) - regularizedDirichletEnergy hu x s := by
    rw [regularizedDirichletEnergy_compAddSmul hu a (T x) hs (by norm_num : (0 : ℝ) < 4),
      regularizedDirichletEnergy_compAddSmul hu a (T x) hs (by norm_num : (0 : ℝ) < 1)]
    simp only [T, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel,
      mul_one, mul_comm s 4]
  have hpoint := hfit (T x) hx'
  rw [hdist, div_pow, hdrop] at hpoint
  exact hpoint

/-- The original radius-ten scaled contract, with its exact public header,
through the shared affine transport proof. -/
theorem IsDomainStationary.exists_affine_gram_plane_of_symmetry_at_scale
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    {a : E} {s : ℝ} (hs : 0 < s)
    (houter : IsQuantitativelySymmetric hu k δ a (10 * s))
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε a (2 * s))
    (hδ : 2 * (5 : ℝ) ^ d * δ ≤ ε / 4) :
    ∃ (P : Submodule ℝ E) (z : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball a (2 * s), weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball a (2 * s), weakTangentialEnergyDensity hu Q y) ∧
      z - a ∈ Pᗮ ∧
      weakSymmetryEnergy hu P a (2 * s) ≤ 7 * (5 : ℝ) ^ d * δ ∧
      ‖z - a‖ ^ 2 ≤ s ^ 2 * (48 * ((k : ℝ) + 1) * (5 : ℝ) ^ d * δ / ε) ∧
      ∀ x ∈ ball a s,
        (ε * volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
            (infDist x (AffineSubspace.mk' z P : Set E) ^ 2 / s ^ 2) ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu x (4 * s) -
              regularizedDirichletEnergy hu x s) := by
  have hball5 : ball a (5 * s) ⊆ Ω :=
    (ball_subset_ball (by linarith only [hs] : 5 * s ≤ 10 * s)).trans houter.2.1
  have hδ' : 2 * ((10 : ℝ) / 2) ^ d * δ ≤ ε / 4 := by
    simpa only [show (10 : ℝ) / 2 = 5 by norm_num] using hδ
  have hh := h.exists_affine_gram_plane_of_outer_symmetry_at_scale hΩ hΩb hk hε
    hs hball5 (by norm_num : (2 : ℝ) ≤ 10) houter hn hδ'
  simp only [show (10 : ℝ) / 2 = 5 by norm_num] at hh
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ := hh
  exact ⟨P, z, hP, hmin, hz, hscore.le, hanchor, hfit⟩

/-- Actual symmetry and nonsymmetry on the SAME ball select one affine plane
with strict score less than `7δ` on that ball. The larger source `B_(5s)(a)`
is retained explicitly for the pointwise regularized energy-drop estimate. -/
theorem IsDomainStationary.exists_affine_gram_plane_of_same_ball_symmetry
    {hu : ∀ i, MemW1pWitness 2 (fun x => u x i) Ω} (h : IsDomainStationary hu)
    (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    {k : ℕ} (hk : k < d) {ε δ : ℝ} (hε : 0 < ε)
    {a : E} {s : ℝ} (hs : 0 < s) (hball5 : ball a (5 * s) ⊆ Ω)
    (houter : IsQuantitativelySymmetric hu k δ a (2 * s))
    (hn : ¬ IsQuantitativelySymmetric hu (k + 1) ε a (2 * s))
    (hδ : 2 * δ ≤ ε / 4) :
    ∃ (P : Submodule ℝ E) (z : E), finrank ℝ P = k ∧
      (∀ Q : Submodule ℝ E, finrank ℝ Q = k →
        (∫ y in ball a (2 * s), weakTangentialEnergyDensity hu P y) ≤
          ∫ y in ball a (2 * s), weakTangentialEnergyDensity hu Q y) ∧
      z - a ∈ Pᗮ ∧
      weakSymmetryEnergy hu P a (2 * s) < 7 * δ ∧
      ‖z - a‖ ^ 2 ≤ s ^ 2 * (48 * ((k : ℝ) + 1) * δ / ε) ∧
      ∀ x ∈ ball a s,
        (ε * volume.real (ball (0 : E) 2) / (24 * ((k : ℝ) + 1))) *
            (infDist x (AffineSubspace.mk' z P : Set E) ^ 2 / s ^ 2) ≤
          ((d : ℝ) / (4 * ((3 : ℝ) ^ (-(d : ℝ)) - (4 : ℝ) ^ (-(d : ℝ))))) *
            (regularizedDirichletEnergy hu x (4 * s) -
              regularizedDirichletEnergy hu x s) := by
  have hδ' : 2 * ((2 : ℝ) / 2) ^ d * δ ≤ ε / 4 := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, one_pow, mul_one] using hδ
  have hh := h.exists_affine_gram_plane_of_outer_symmetry_at_scale hΩ hΩb hk hε
    hs hball5 (le_refl (2 : ℝ)) houter hn hδ'
  simpa only [show (2 : ℝ) / 2 = 1 by norm_num, one_pow, mul_one] using hh

end DeGiorgi
end
