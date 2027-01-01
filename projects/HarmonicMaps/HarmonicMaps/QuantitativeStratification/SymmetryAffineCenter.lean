/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.Geometry.AffineDistance

/-!
# Affine-offset center change for the actual weak symmetry score

The normal translation of the chosen affine plane is retained as an actual
energy error. Stationarity and a lower energy bound are not required.

Source: Chow--Jiang--Naber, working v48, Chapter9.tex,
`e:annular_decomp:affine_center_score`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem norm_sub_sq_le_two_mul {F : Type*} [NormedAddCommGroup F] (a b : F) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hh := pow_le_pow_left₀ (norm_nonneg (a - b)) (norm_sub_le a b) 2
  nlinarith only [hh, sq_nonneg (‖a‖ - ‖b‖)]

/-- Translating the center while retaining the same direction plane costs only
its normal affine offset times the actual energy on the inner ball. The exact
volume ratio and both scale coefficients are retained. -/
theorem weakSymmetryEnergy_le_affine_offset_of_ball_subset
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (P : Submodule ℝ E) {x z : E} {r R : ℝ} (hr : 0 < r)
    (hball : ball z R ⊆ Ω) (hcontain : ball x r ⊆ ball z R) :
    weakSymmetryEnergy hu P x r ≤
      ((r / R) ^ 2 + 2) * (R / r) ^ d * weakSymmetryEnergy hu P z R +
        2 * (infDist x (AffineSubspace.mk' z P : Set E)) ^ 2 *
          (⨍ y in ball x r, weakEnergyDensity hu y) := by
  have hR : 0 < R := (dist_nonneg : 0 ≤ dist x z).trans_lt
    (hcontain (mem_ball_self hr))
  let f : E → ℝ := fun y => R ^ 2 * weakTangentialEnergyDensity hu P y +
    ‖weakDifferential hu y (Pᗮ.starProjection (y - z))‖ ^ 2
  let C : ℝ := (r / R) ^ 2 + 2
  let a : ℝ := ‖Pᗮ.starProjection (x - z)‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hf : IntegrableOn f (ball z R) :=
    (((integrable_weakTangentialEnergyDensity hu P).mono_set hball).const_mul _).add
      (memLp_weakDifferential_apply_linear_sub_on_ball hu z hball
        Pᗮ.starProjection).norm.integrable_sq
  have hf0 (y : E) : 0 ≤ f y :=
    add_nonneg (mul_nonneg (sq_nonneg _) (weakTangentialEnergyDensity_nonneg hu P y))
      (sq_nonneg _)
  have hin := hcontain.trans hball
  have hfi := hf.mono_set hcontain
  have he := (integrable_weakEnergyDensity hu).mono_set hin
  have hs : IntegrableOn (fun y => r ^ 2 * weakTangentialEnergyDensity hu P y +
      ‖weakDifferential hu y (Pᗮ.starProjection (y - x))‖ ^ 2) (ball x r) :=
    (((integrable_weakTangentialEnergyDensity hu P).mono_set hin).const_mul _).add
      (memLp_weakDifferential_apply_linear_sub_on_ball hu x hin
        Pᗮ.starProjection).norm.integrable_sq
  have hav := average_ball_le_mul_average_ball_of_subset volume x z hr hcontain hf
    (Eventually.of_forall hf0)
  rw [finrank_euclideanSpace_fin] at hav
  have hpoint (y : E) :
      r ^ 2 * weakTangentialEnergyDensity hu P y +
          ‖weakDifferential hu y (Pᗮ.starProjection (y - x))‖ ^ 2 ≤
        C * f y + (2 * a ^ 2) * weakEnergyDensity hu y := by
    have hv : y - x = (y - z) - (x - z) := by abel
    have hrad := norm_sub_sq_le_two_mul
      (weakDifferential hu y (Pᗮ.starProjection (y - z)))
      (weakDifferential hu y (Pᗮ.starProjection (x - z)))
    have hb := norm_weakDifferential_apply_sq_le hu y (Pᗮ.starProjection (x - z))
    have hrad' : ‖weakDifferential hu y (Pᗮ.starProjection (y - x))‖ ^ 2 ≤
        2 * ‖weakDifferential hu y (Pᗮ.starProjection (y - z))‖ ^ 2 +
          2 * a ^ 2 * weakEnergyDensity hu y := by
      rw [hv, map_sub, map_sub]
      dsimp only [a]
      nlinarith only [hrad, hb]
    have hTbase : R ^ 2 * weakTangentialEnergyDensity hu P y ≤ f y :=
      le_add_of_nonneg_right
        (sq_nonneg ‖weakDifferential hu y (Pᗮ.starProjection (y - z))‖)
    have ht := mul_le_mul_of_nonneg_left hTbase (sq_nonneg (r / R))
    have hscale : (r / R) ^ 2 * R ^ 2 = r ^ 2 := by
      field_simp [hR.ne']
    have ht' : r ^ 2 * weakTangentialEnergyDensity hu P y ≤ (r / R) ^ 2 * f y := by
      dsimp only [f] at *
      rw [← mul_assoc, hscale] at ht
      exact ht
    have hradle : ‖weakDifferential hu y (Pᗮ.starProjection (y - z))‖ ^ 2 ≤ f y :=
      le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg _) (weakTangentialEnergyDensity_nonneg hu P y))
    dsimp only [C]
    nlinarith only [ht', hrad', hradle]
  have hinner : weakSymmetryEnergy hu P x r ≤
      C * (⨍ y in ball x r, f y) +
        (2 * a ^ 2) * (⨍ y in ball x r, weakEnergyDensity hu y) := by
    have hadd := average_add (hfi.const_mul C) (he.const_mul (2 * a ^ 2))
    have hid : (⨍ y in ball x r, C * f y + (2 * a ^ 2) * weakEnergyDensity hu y) =
        C * (⨍ y in ball x r, f y) +
          (2 * a ^ 2) * (⨍ y in ball x r, weakEnergyDensity hu y) := by
      simpa only [Pi.add_apply, average_const_mul] using! hadd
    rw [← hid]
    exact average_mono_ae hs ((hfi.const_mul C).add (he.const_mul (2 * a ^ 2)))
      (Eventually.of_forall hpoint)
  have hmul := mul_le_mul_of_nonneg_left hav hC
  rw [AffineSubspace.infDist_mk'_eq_norm_starProjection_orthogonal]
  change weakSymmetryEnergy hu P x r ≤
    C * (R / r) ^ d * (⨍ y in ball z R, f y) +
      (2 * a ^ 2) * (⨍ y in ball x r, weakEnergyDensity hu y)
  nlinarith only [hinner, hmul]

/-- A relative affine-plane offset and actual scaled energy give a uniform
center-change error. The scaled energy is a natural independent analytic input;
it is subsequently discharged from stationarity and total energy. -/
theorem weakSymmetryEnergy_le_of_affine_offset_and_scaled_energy
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (P : Submodule ℝ E) {x z : E} {r R η Λ δ : ℝ} (hr : 0 < r)
    (hball : ball z R ⊆ Ω) (hcontain : ball x r ⊆ ball z R)
    (hscore : weakSymmetryEnergy hu P z R ≤ δ)
    (hoff : infDist x (AffineSubspace.mk' z P : Set E) ≤ η * r)
    (henergy : r ^ 2 * (⨍ y in ball x r, weakEnergyDensity hu y) ≤ Λ) :
    weakSymmetryEnergy hu P x r ≤
      ((r / R) ^ 2 + 2) * (R / r) ^ d * δ + 2 * η ^ 2 * Λ := by
  have hR : 0 < R := (dist_nonneg : 0 ≤ dist x z).trans_lt
    (hcontain (mem_ball_self hr))
  have he0 : 0 ≤ (⨍ y in ball x r, weakEnergyDensity hu y) :=
    average_nonneg (weakEnergyDensity_nonneg hu)
  have hsq := pow_le_pow_left₀ (infDist_nonneg :
    0 ≤ infDist x (AffineSubspace.mk' z P : Set E)) hoff 2
  have hoffmul := mul_le_mul_of_nonneg_right hsq he0
  have he := mul_le_mul_of_nonneg_left henergy (sq_nonneg η)
  have hs := weakSymmetryEnergy_le_affine_offset_of_ball_subset hu P hr hball hcontain
  have hsm := mul_le_mul_of_nonneg_left hscore
    (show 0 ≤ ((r / R) ^ 2 + 2) * (R / r) ^ d by positivity)
  nlinarith only [hs, hsm, hoffmul, he]

end DeGiorgi
