/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.ConeSplitting
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.QuantitativeStratification.SymmetryScale
import HarmonicMaps.Geometry.AffineDistance

/-!
# High-energy centers lie near a lower-dimensional affine plane

The original radius-16 source and upper baseline are preserved. Uniform radial
and pinching tolerances depend on the requested inner symmetry tolerance, before
choosing the map, target dimension, rank, center set or scale. No whole-ball cover
or content/packing conclusion is asserted.
Source: Chow--Jiang--Naber, v61 Chapter9,
`l:annular_decomp:fixed_baseline_localization`.
-/
open Set Metric MeasureTheory
noncomputable section

namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Contrapositive cone splitting localizes actual radial-symmetry centers. -/
theorem exists_low_rank_tube_of_radial_symmetry_centers
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (hΩb : Bornology.IsBounded Ω) {k : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin d)))
    {τ M R ε : ℝ} (hτ : 0 < τ) (hM : 0 ≤ M) (hR : 1 + M ≤ R)
    (hS : ∀ b ∈ S, ‖b - a‖ ≤ M)
    (hbase : IsQuantitativelySymmetric hu 0 ε a R)
    (hcenters : ∀ b ∈ S, IsQuantitativelySymmetric hu 0 ε b R)
    (hnot : ¬ IsQuantitativelySymmetric hu k
      (coneSplittingConstant d τ M R * ε) a 1) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
      ∀ b ∈ S, infDist (b - a) (L : Set (EuclideanSpace ℝ (Fin d))) < τ := by
  classical
  rcases Submodule.exists_low_rank_tube_or_separated_vectors
      ((fun b => b - a) '' S) hτ k with ⟨L, _, hL, hnear⟩ | ⟨v, hv, hsep⟩
  · exact ⟨L, hL, fun b hb => hnear _ ⟨b, hb, rfl⟩⟩
  · choose b hb hba using hv
    have heq : (fun i => b i - a) = v := funext hba
    exact False.elim (hnot (hbase.cone_splitting hΩb a b hτ hM hR
      (fun i => hS _ (hb i)) (by simpa only [heq, hba] using hsep)
      (fun i => hcenters _ (hb i))))

private theorem bounded_affine_preimage
    (hΩb : Bornology.IsBounded Ω) (a : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded ((fun y => a + r • y) ⁻¹' Ω) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball a).mp hΩb
  apply (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R / r)).subset
  intro y hy
  have h := hR hy
  change dist (a + r • y) a < R at h
  simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at h
  change dist y 0 < R / r
  rw [dist_zero_right, lt_div_iff₀ hr]
  simpa only [mul_comm] using h

/-- High energy relative to the original fixed baseline localizes near a
lower-rank affine plane. No local replacement supremum or covering premise is used.

The baseline is required only on `W`, together with its original radius-16 source
windows. The final statement concerns the actual high-energy centers in `W`.
-/
theorem IsDomainStationary.exists_low_rank_tube_of_high_regularized_energy
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω} (h : IsDomainStationary hu)
    (hd : 0 < d) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (W : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d))
    {k : ℕ} {s τ M ξ ε : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 < τ)
    (hsource : ∀ y ∈ W, ball y 16 ⊆ Ω)
    (hupper : ∀ y ∈ W, regularizedDirichletEnergy hu y 16 ≤ M)
    (hbase : IsQuantitativelySymmetric hu 0 ε a (8 * s))
    (hpinch : radialSymmetryConstant d * ξ ≤ ε)
    (hnot : ¬ IsQuantitativelySymmetric hu k
      (coneSplittingConstant d (τ / 4) (1 / 4) 2 * ε) a (4 * s)) :
    ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
      ∀ y ∈ W ∩ ball a s, M - ξ < regularizedDirichletEnergy hu y (8 * s) →
        infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) < τ * s := by
  classical
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z => a + (4 * s) • z
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => (4 * s)⁻¹ • (y - a)
  let S := {y ∈ W ∩ ball a s | M - ξ < regularizedDirichletEnergy hu y (8 * s)}
  have hs4 : 0 < 4 * s := by positivity
  let hv (j : Fin n) := (hu j).compAddSmul a hs4.ne'
  have hFT (y : EuclideanSpace ℝ (Fin d)) : F (T y) = y := by
    simp only [F, T, smul_smul, mul_inv_cancel₀ hs4.ne', one_smul, add_sub_cancel]
  have hbasev : IsQuantitativelySymmetric hv 0 ε 0 2 := by
    apply (isQuantitativelySymmetric_compAddSmul_iff hu 0 ε a 0 hs4 2).mpr
    simpa only [smul_zero, add_zero, show 4 * s * 2 = 8 * s by ring] using hbase
  have hcenters (z) (hz : z ∈ T '' S) : IsQuantitativelySymmetric hv 0 ε z 2 := by
    obtain ⟨y, hy, rfl⟩ := hz
    have h16s : 16 * s ≤ 16 := by linarith only [hs1]
    have hmono := h.monotoneOn_regularizedDirichletEnergy hΩ hΩb y
      (hsource y hy.1.1) ⟨by positivity, h16s⟩ ⟨by norm_num, le_rfl⟩ h16s
    have hdrop : regularizedDirichletEnergy hu y (16 * s) -
        regularizedDirichletEnergy hu y (8 * s) < ξ := by
      have h16 := hmono.trans (hupper y hy.1.1)
      linarith only [h16, hy.2]
    have hsym := h.isQuantitativelySymmetric_zero_of_energyDrop_lt hd hΩ hΩb y
      (by positivity : 0 < 8 * s)
      ((ball_subset_ball (by linarith only [h16s] : 2 * (8 * s) ≤ 16)).trans
        (hsource y hy.1.1))
      (show radialSymmetryConstant d *
        (regularizedDirichletEnergy hu y (2 * (8 * s)) -
          regularizedDirichletEnergy hu y (8 * s)) < ε from by
        have hm := mul_lt_mul_of_pos_left hdrop (radialSymmetryConstant_pos hd)
        rw [show 2 * (8 * s) = 16 * s by ring]
        exact hm.trans_le hpinch)
    apply (isQuantitativelySymmetric_compAddSmul_iff hu 0 ε a (T y) hs4 2).mpr
    change IsQuantitativelySymmetric hu 0 ε (F (T y)) (4 * s * 2)
    rw [hFT, show 4 * s * 2 = 8 * s by ring]
    exact hsym
  have hnorm (z) (hz : z ∈ T '' S) : ‖z - 0‖ ≤ (1 / 4 : ℝ) := by
    obtain ⟨y, hy, rfl⟩ := hz
    have hy' : ‖y - a‖ < s := hy.1.2
    rw [sub_zero]
    change ‖(4 * s)⁻¹ • (y - a)‖ ≤ (1 / 4 : ℝ)
    simp only [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs4).le]
    apply (inv_mul_le_iff₀ hs4).mpr
    nlinarith only [hy'.le]
  have hnotv : ¬ IsQuantitativelySymmetric hv k
      (coneSplittingConstant d (τ / 4) (1 / 4) 2 * ε) 0 1 := by
    intro hsym
    apply hnot
    have hh := (isQuantitativelySymmetric_compAddSmul_iff hu k _ a 0 hs4 1).mp hsym
    simpa only [smul_zero, add_zero, mul_one] using hh
  obtain ⟨L, hL, hnear⟩ := exists_low_rank_tube_of_radial_symmetry_centers hv
    (bounded_affine_preimage hΩb a hs4) 0 (T '' S)
    (by positivity : 0 < τ / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : 1 + (1 / 4 : ℝ) ≤ 2) hnorm hbasev hcenters hnotv
  refine ⟨L, hL, ?_⟩
  intro y hy he
  have hh := hnear (T y) ⟨y, ⟨hy, he⟩, rfl⟩
  have hdist (z : EuclideanSpace ℝ (Fin d)) :
      infDist z (L : Set (EuclideanSpace ℝ (Fin d))) = ‖Lᗮ.starProjection z‖ := by
    simpa only [Submodule.orthogonal_orthogonal] using
      (Lᗮ.norm_starProjection_eq_infDist z).symm
  rw [sub_zero, hdist] at hh
  dsimp only [T] at hh
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs4).le] at hh
  rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal]
  have hh' := (inv_mul_lt_iff₀ hs4).mp hh
  nlinarith only [hh']

/-- Uniform tolerances for localization relative to the unchanged radius-16
baseline. They precede the map, target dimension, rank, center set and scale. -/
theorem exists_high_energy_localization_tolerances (d : ℕ) (hd : 0 < d)
    {τ ε' : ℝ} (hτ : 0 < τ) (hε' : 0 < ε') :
    ∃ δ > (0 : ℝ), ∃ ξ > (0 : ℝ),
      ∀ {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
        {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω),
        IsDomainStationary hu → MeasurableSet Ω → Bornology.IsBounded Ω →
        ∀ (W : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d))
          {k : ℕ} {s M : ℝ}, 0 < s → s ≤ 1 →
          (∀ y ∈ W, ball y 16 ⊆ Ω) →
          (∀ y ∈ W, regularizedDirichletEnergy hu y 16 ≤ M) →
          IsQuantitativelySymmetric hu 0 δ a (10 * s) →
          ¬ IsQuantitativelySymmetric hu k ε' a (4 * s) →
          ∃ L : Submodule ℝ (EuclideanSpace ℝ (Fin d)), Module.finrank ℝ L < k ∧
            ∀ y ∈ W ∩ ball a s,
              M - ξ < regularizedDirichletEnergy hu y (8 * s) →
              infDist y (AffineSubspace.mk' a L : Set (EuclideanSpace ℝ (Fin d))) <
                τ * s := by
  let C := coneSplittingConstant d (τ / 4) (1 / 4) 2
  have hC : 0 < C := coneSplittingConstant_pos d (τ / 4) (1 / 4) (by norm_num)
  let ε := ε' / C
  have hε : 0 < ε := div_pos hε' hC
  let D := (5 / 4 : ℝ) ^ d
  have hD : 0 < D := pow_pos (by norm_num) d
  let δ := ε / (2 * D)
  let ξ := ε / (2 * radialSymmetryConstant d)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hD)
  have hξ : 0 < ξ := div_pos hε (mul_pos (by norm_num) (radialSymmetryConstant_pos hd))
  refine ⟨δ, hδ, ξ, hξ, ?_⟩
  intro n Ω u hu h hΩ hΩb W a k s M hs hs1 hsource hupper hbase hnot
  have hbase8 : IsQuantitativelySymmetric hu 0 ε a (8 * s) := by
    obtain ⟨_, hball, P, hP, hscore⟩ := hbase
    refine ⟨by positivity, (ball_subset_ball (by linarith)).trans hball, P, hP, ?_⟩
    have hscale := weakSymmetryEnergy_le_scale_ratio hu P a
      (by positivity : 0 < 8 * s) (by linarith : 8 * s ≤ 10 * s) hball
    have hratio : (10 * s) / (8 * s) = (5 / 4 : ℝ) := by
      field_simp [hs.ne']
      ring
    rw [hratio] at hscale
    have hstrict := hscale.trans_lt (mul_lt_mul_of_pos_left hscore hD)
    have hvalue : D * δ = ε / 2 := by
      dsimp only [δ]
      field_simp [hD.ne']
    exact hstrict.trans_le (by rw [hvalue]; linarith only [hε])
  have hpinch : radialSymmetryConstant d * ξ ≤ ε := by
    have he : radialSymmetryConstant d * ξ = ε / 2 := by
      dsimp only [ξ]
      field_simp [(radialSymmetryConstant_pos hd).ne']
    rw [he]
    linarith only [hε]
  apply h.exists_low_rank_tube_of_high_regularized_energy hd hΩ hΩb W a hs hs1 hτ
    hsource hupper hbase8 hpinch
  have he : coneSplittingConstant d (τ / 4) (1 / 4) 2 * ε = ε' := by
    change C * (ε' / C) = ε'
    field_simp [hC.ne']
  simpa only [he] using hnot

end DeGiorgi
