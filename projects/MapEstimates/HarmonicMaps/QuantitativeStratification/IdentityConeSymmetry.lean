/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IdentityCone
import HarmonicMaps.QuantitativeStratification.Symmetry
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Directional and symmetry-score bounds for the normalization cone

The actual directional differential is bounded below on an explicit off-center
ball in every source dimension at least three. The original three-dimensional
score bound reuses this estimate; its public contract is unchanged.

Source: Chow--Jiang--Naber, Chapter 9, `p:annular_decomp:identity_cone_score`,
and the cylindrical example in Chapter 5, working book V126. No spherical-moment
formula or invariance of an unspecified plane is assumed.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi

private abbrev ConeSpace := EuclideanSpace ℝ (Fin 3)

private theorem cone_exists_orthogonal_unit_pair
    (P : Submodule ℝ ConeSpace) (hP : P ≠ ⊥) :
    ∃ e w : ConeSpace, e ∈ P ∧ ‖e‖ = 1 ∧ ‖w‖ = 1 ∧ inner ℝ e w = 0 := by
  obtain ⟨v, hv, hv0⟩ := P.ne_bot_iff.mp hP
  let e := NormedSpace.normalize v
  have he : ‖e‖ = 1 := NormedSpace.norm_normalize hv0
  have he0 : e ≠ 0 := by
    intro h
    simp only [h, norm_zero] at he
    norm_num at he
  have hK : (ℝ ∙ e)ᗮ ≠ (⊥ : Submodule ℝ ConeSpace) := by
    intro h
    have hdim := (ℝ ∙ e).finrank_add_finrank_orthogonal
    rw [h, finrank_bot, add_zero,
      finrank_span_singleton he0, finrank_euclideanSpace_fin] at hdim
    norm_num at hdim
  obtain ⟨z, hz, hz0⟩ := ((ℝ ∙ e)ᗮ).ne_bot_iff.mp hK
  refine ⟨e, NormedSpace.normalize z, P.smul_mem _ hv, he,
    NormedSpace.norm_normalize hz0, ?_⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (((ℝ ∙ e)ᗮ).smul_mem ‖z‖⁻¹ hz)

private theorem cone_two_direction_bessel {d : ℕ}
    (x e w : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : inner ℝ e w = 0) :
    (inner ℝ x e) ^ 2 + (inner ℝ x w) ^ 2 ≤ ‖x‖ ^ 2 := by
  have hwe : inner ℝ w e = 0 := by rw [real_inner_comm]; exact hew
  have hnonneg : 0 ≤ inner ℝ
      (x - (inner ℝ x e) • e - (inner ℝ x w) • w)
      (x - (inner ℝ x e) • e - (inner ℝ x w) • w) := by
    simpa only [RCLike.re_to_real] using (inner_self_nonneg (𝕜 := ℝ)
      (x := x - (inner ℝ x e) • e - (inner ℝ x w) • w))
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, hw, one_pow,
    hew, hwe, mul_zero, sub_zero, real_inner_comm e x,
    real_inner_comm w x] at hnonneg
  rw [real_inner_comm e x, real_inner_comm w x]
  nlinarith only [hnonneg]

private theorem cone_direction_norm_sq {d : ℕ} (hd : 3 ≤ d) (S : ℝ)
    (x e : EuclideanSpace ℝ (Fin d))
    (hx : x ≠ 0) (he : ‖e‖ = 1) :
    ‖weakDifferential (normalizeCoordinateWitness hd S) x e‖ ^ 2 =
      (‖x‖ ^ 2 - (inner ℝ x e) ^ 2) / ‖x‖ ^ 4 := by
  rw [weakDifferential_normalizeCoordinateWitness, ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow,
    real_inner_comm e x]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

private theorem cone_off_center_ball_geometry {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ = 1)
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ball ((R / 2) • w) (R / 4)) :
    R / 4 < inner ℝ x w ∧ ‖x‖ < 3 * R / 4 := by
  have hdist : dist x ((R / 2) • w) < R / 4 := hx
  have hnorm : ‖(R / 2) • w‖ = R / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hw, mul_one]
  have htriangle := dist_triangle x ((R / 2) • w) 0
  rw [dist_zero_right, dist_zero_right, hnorm] at htriangle
  have hinner := real_inner_le_norm ((R / 2) • w - x) w
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at hinner
  have hreverse : ‖(R / 2) • w - x‖ < R / 4 := by
    simpa only [← dist_eq_norm, dist_comm] using hdist
  constructor <;> linarith only [hdist, htriangle, hinner, hreverse]

/-- On a transverse off-center ball, the actual normalization differential in
any unit direction has a uniform squared-norm lower bound. This pointwise
estimate holds for every source dimension in which the normalization witness
is defined; it imposes no extra source-ball containment on its stored gradient. -/
theorem div_le_sq_norm_weakDifferential_normalizeCoordinateWitness
    {d : ℕ} (hd : 3 ≤ d) (S : ℝ) (e w : EuclideanSpace ℝ (Fin d))
    (he : ‖e‖ = 1) (hw : ‖w‖ = 1) (hew : inner ℝ e w = 0)
    {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ball ((R / 2) • w) (R / 4)) :
    16 / (81 * R ^ 2) ≤
      ‖weakDifferential (normalizeCoordinateWitness hd S) x e‖ ^ 2 := by
  obtain ⟨hinner, hnorm⟩ := cone_off_center_ball_geometry w hw hR hx
  have hinner0 : 0 < inner ℝ x w := (by positivity : 0 < R / 4).trans hinner
  have hx0 : x ≠ 0 := by
    intro h
    simp only [h, inner_zero_left] at hinner0
    exact (lt_irrefl 0) hinner0
  have hnorm0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hinner_sq : (R / 4) ^ 2 ≤ (inner ℝ x w) ^ 2 :=
    (sq_le_sq₀ (by positivity) hinner0.le).mpr hinner.le
  have hbessel := cone_two_direction_bessel x e w he hw hew
  have hnum : (R / 4) ^ 2 ≤ ‖x‖ ^ 2 - (inner ℝ x e) ^ 2 := by
    linarith only [hinner_sq, hbessel]
  have hden : ‖x‖ ^ 4 ≤ (3 * R / 4) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm.le 4
  rw [cone_direction_norm_sq hd S x e hx0 he]
  apply (div_le_div_iff₀ (by positivity : 0 < 81 * R ^ 2)
    (pow_pos hnorm0 4)).mpr
  have hmul := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ 81 * R ^ 2)
  nlinarith only [hden, hmul]

/-- Every nonzero plane has a uniformly positive actual symmetry score for the
three-dimensional identity cone, on every positive source-admissible centered
ball. The score includes its perpendicular radial term. -/
theorem one_div_le_weakSymmetryEnergy_normalizeCoordinateWitness
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (hP : P ≠ ⊥)
    {S R : ℝ} (hR : 0 < R) (hRS : R ≤ S) :
    (1 / 324 : ℝ) ≤ weakSymmetryEnergy
      (normalizeCoordinateWitness (by norm_num : 3 ≤ 3) S) P 0 R := by
  obtain ⟨e, w, heP, he, hw, hew⟩ := cone_exists_orthogonal_unit_pair P hP
  let hu := normalizeCoordinateWitness (by norm_num : 3 ≤ 3) S
  let T := weakTangentialEnergyDensity hu P
  have hsub : ball ((R / 2) • w) (R / 4) ⊆ ball (0 : ConeSpace) R := by
    intro x hx
    have hnorm := (cone_off_center_ball_geometry w hw hR hx).2
    exact mem_ball_zero_iff.mpr (by linarith only [hnorm, hR])
  have hsource : ball (0 : ConeSpace) R ⊆ ball 0 S := ball_subset_ball hRS
  have hi : IntegrableOn T (ball (0 : ConeSpace) R) :=
    (integrable_weakTangentialEnergyDensity hu P).mono_set hsource
  have hpoint : ∀ x ∈ ball ((R / 2) • w) (R / 4), 16 / (81 * R ^ 2) ≤ T x := by
    intro x hx
    have hdir := norm_weakDifferential_apply_sq_le_tangentialEnergyDensity hu P x heP
    rw [he, one_pow, mul_one] at hdir
    exact (div_le_sq_norm_weakDifferential_normalizeCoordinateWitness
      (by norm_num : 3 ≤ 3) S e w he hw hew hR hx).trans hdir
  have havg : 16 / (81 * R ^ 2) ≤
      ⨍ x in ball ((R / 2) • w) (R / 4), T x := by
    have h := average_mono_ae (integrableOn_const measure_ball_ne_top) (hi.mono_set hsub)
      (show (fun _ => 16 / (81 * R ^ 2)) ≤ᵐ[volume.restrict
          (ball ((R / 2) • w) (R / 4))] T from by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hpoint x hx)
    rwa [setAverage_const (measure_ball_pos volume _ (by positivity : 0 < R / 4)).ne'
      measure_ball_ne_top] at h
  have hcompare := average_ball_le_mul_average_ball_of_subset volume
    ((R / 2) • w) (0 : ConeSpace) (by positivity : 0 < R / 4) hsub hi
    (Eventually.of_forall fun x => weakTangentialEnergyDensity_nonneg hu P x)
  have hratio : R / (R / 4) = (4 : ℝ) := by field_simp [hR.ne']
  rw [finrank_euclideanSpace_fin, hratio] at hcompare
  norm_num only [show (4 : ℝ) ^ 3 = 64 by norm_num] at hcompare
  have hscaled := mul_le_mul_of_nonneg_left (havg.trans hcompare) (sq_nonneg R)
  have hcancel : R ^ 2 * (16 / (81 * R ^ 2)) = (16 / 81 : ℝ) := by
    field_simp [hR.ne']
  rw [hcancel] at hscaled
  have hscore := sq_mul_tangential_average_le_weakSymmetryEnergy hu P 0 hsource
  change (1 / 324 : ℝ) ≤ weakSymmetryEnergy hu P 0 R
  dsimp only [T] at hscaled
  nlinarith only [hscaled, hscore]

end DeGiorgi
end
