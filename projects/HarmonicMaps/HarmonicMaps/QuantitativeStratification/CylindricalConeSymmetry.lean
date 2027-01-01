/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CylindricalExtension
import HarmonicMaps.Analysis.Normed.Module.FunctionalKernel
import HarmonicMaps.QuantitativeStratification.IdentityConeSymmetry
import HarmonicMaps.QuantitativeStratification.Strata

/-!
# Quantitative symmetry obstruction for the cylindrical normalization cone

Every plane of rank at least two has actual score at least 1/1296 at an axial
center and every positive source-admissible radius. A transverse direction
in the plane and the shared normalization estimate give the lower bound on an
off-center four-dimensional ball. The volume comparison contributes 4^4.
The actual axis segment belongs to the rank-one quantitative stratum.

Source: Chow--Jiang--Naber, Chapter 1, `ex:cone_projection2`, and the worked
quantitative-stratum paragraph in Chapter 5, complete working book V126.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi

private abbrev CylinderSpace := EuclideanSpace ℝ (Fin 4)
private abbrev TransverseSpace := EuclideanSpace ℝ (Fin 3)

private theorem cylindrical_norm_sq (x : CylinderSpace) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + ‖(EuclideanSpace.finSuccEquivProd 3 x).2‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = ∑ i : Fin 4, (x i) ^ 2 := EuclideanSpace.real_norm_sq_eq x
    _ = (x 0) ^ 2 + ∑ i : Fin 3, (x i.succ) ^ 2 := Fin.sum_univ_succ _
    _ = _ := by rw [EuclideanSpace.real_norm_sq_eq]; rfl

private theorem cylindrical_tail_norm_le (x : CylinderSpace) :
    ‖(EuclideanSpace.finSuccEquivProd 3 x).2‖ ≤ ‖x‖ := by
  have h := cylindrical_norm_sq x
  nlinarith only [h, sq_nonneg (x 0), norm_nonneg x,
    norm_nonneg (EuclideanSpace.finSuccEquivProd 3 x).2]

private theorem cylindrical_tail_dist_le (x y : CylinderSpace) :
    dist (EuclideanSpace.finSuccEquivProd 3 x).2
      (EuclideanSpace.finSuccEquivProd 3 y).2 ≤ dist x y := by
  simpa only [dist_eq_norm, map_sub, Prod.snd_sub] using cylindrical_tail_norm_le (x - y)

private theorem cylindrical_lift_norm (w : TransverseSpace) :
    ‖(EuclideanSpace.finSuccEquivProd 3).symm (0, w)‖ = ‖w‖ := by
  let x := (EuclideanSpace.finSuccEquivProd 3).symm (0, w)
  have hzero : x 0 = 0 :=
    congrArg Prod.fst ((EuclideanSpace.finSuccEquivProd 3).apply_symm_apply (0, w))
  have htail : (EuclideanSpace.finSuccEquivProd 3 x).2 = w :=
    congrArg Prod.snd ((EuclideanSpace.finSuccEquivProd 3).apply_symm_apply (0, w))
  have h := cylindrical_norm_sq x
  rw [hzero, htail, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg w)).mp h

private theorem cylindrical_axis_coordinates (t : ℝ) :
    EuclideanSpace.finSuccEquivProd 3 (EuclideanSpace.single 0 t) = (t, 0) := by
  have hsingle : (EuclideanSpace.single 0 t : CylinderSpace) =
      t • EuclideanSpace.single 0 1 := by
    ext i
    simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hsingle, map_smul, EuclideanSpace.finSuccEquivProd_single_zero]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]

private theorem cylindrical_transverse_unit_pair
    (P : Submodule ℝ CylinderSpace) (hP : 2 ≤ Module.finrank ℝ P) :
    ∃ v : CylinderSpace, ∃ w : TransverseSpace,
      v ∈ P ∧ ‖v‖ = 1 ∧ v 0 = 0 ∧
      ‖(EuclideanSpace.finSuccEquivProd 3 v).2‖ = 1 ∧ ‖w‖ = 1 ∧
      inner ℝ (EuclideanSpace.finSuccEquivProd 3 v).2 w = 0 := by
  obtain ⟨v, hvP, hv, hv0⟩ := P.exists_unit_mem_ker_of_two_le_finrank hP
    (EuclideanSpace.proj 0).toLinearMap
  change v 0 = 0 at hv0
  have htail : ‖(EuclideanSpace.finSuccEquivProd 3 v).2‖ = 1 := by
    have h := cylindrical_norm_sq v
    rw [hv, hv0, one_pow, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    nlinarith only [h, norm_nonneg (EuclideanSpace.finSuccEquivProd 3 v).2]
  obtain ⟨w, _, hw, hew⟩ :=
    (⊤ : Submodule ℝ TransverseSpace).exists_unit_mem_ker_of_two_le_finrank
      (by simp) (innerSL ℝ (EuclideanSpace.finSuccEquivProd 3 v).2).toLinearMap
  exact ⟨v, w, hvP, hv, hv0, htail, hw, hew⟩

/-- Every plane of rank at least two has a uniformly positive actual symmetry
score at every axial center and every positive source-admissible scale for the
four-dimensional cylindrical normalization cone. -/
theorem one_div_le_weakSymmetryEnergy_cylindricalNormalize
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin 4)))
    (hP : 2 ≤ Module.finrank ℝ P) {a b S t R : ℝ} (hR : 0 < R)
    (hsource : ball (EuclideanSpace.single 0 t) R ⊆
      (EuclideanSpace.finSuccEquivProd 3) ⁻¹'
        (Ioo a b ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) S)) :
    (1 / 1296 : ℝ) ≤ weakSymmetryEnergy
      (fun j => MemW1pWitness.constantAxialExtension
        (normalizeCoordinateWitness (by norm_num : 3 ≤ 3) S j) a b)
      P (EuclideanSpace.single 0 t) R := by
  obtain ⟨v, w, hvP, hv, _, hvtail, hw, hvw⟩ := cylindrical_transverse_unit_pair P hP
  let hu := fun j => MemW1pWitness.constantAxialExtension
    (normalizeCoordinateWitness (by norm_num : 3 ≤ 3) S j) a b
  let c : CylinderSpace := EuclideanSpace.single 0 t
  let z : CylinderSpace := c + (EuclideanSpace.finSuccEquivProd 3).symm (0, (R / 2) • w)
  let T := weakTangentialEnergyDensity hu P
  have hzc : dist z c = R / 2 := by
    change ‖c + (EuclideanSpace.finSuccEquivProd 3).symm (0, (R / 2) • w) - c‖ = _
    rw [add_sub_cancel_left, cylindrical_lift_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < R / 2), hw, mul_one]
  have hztail : (EuclideanSpace.finSuccEquivProd 3 z).2 = (R / 2) • w := by
    simp only [z, map_add, Prod.snd_add, c, cylindrical_axis_coordinates,
      ContinuousLinearEquiv.apply_symm_apply, zero_add]
  have hsub : ball z (R / 4) ⊆ ball c R := by
    intro x hx
    have htri := dist_triangle x z c
    rw [hzc] at htri
    have hdist : dist x z < R / 4 := hx
    change dist x c < R
    linarith only [htri, hdist, hR]
  have hi : IntegrableOn T (ball c R) :=
    (integrable_weakTangentialEnergyDensity hu P).mono_set hsource
  have hpoint : ∀ x ∈ ball z (R / 4), 16 / (81 * R ^ 2) ≤ T x := by
    intro x hx
    have hxtail : (EuclideanSpace.finSuccEquivProd 3 x).2 ∈
        ball ((R / 2) • w) (R / 4) := by
      have h := (cylindrical_tail_dist_le x z).trans_lt hx
      rwa [hztail] at h
    have hcone := div_le_sq_norm_weakDifferential_normalizeCoordinateWitness
      (by norm_num : 3 ≤ 3) S
      (EuclideanSpace.finSuccEquivProd 3 v).2 w hvtail hw hvw hR hxtail
    have hdir := norm_weakDifferential_apply_sq_le_tangentialEnergyDensity hu P x hvP
    rw [hv, one_pow, mul_one] at hdir
    have hformula := weakDifferential_constantAxialExtension
      (normalizeCoordinateWitness (by norm_num : 3 ≤ 3) S) a b x v
    change weakDifferential hu x v = _ at hformula
    rw [hformula] at hdir
    exact hcone.trans hdir
  have havg : 16 / (81 * R ^ 2) ≤ ⨍ x in ball z (R / 4), T x := by
    have h := average_mono_ae (integrableOn_const measure_ball_ne_top) (hi.mono_set hsub)
      (show (fun _ => 16 / (81 * R ^ 2)) ≤ᵐ[volume.restrict (ball z (R / 4))] T from by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hpoint x hx)
    rwa [setAverage_const (measure_ball_pos volume _ (by positivity : 0 < R / 4)).ne'
      measure_ball_ne_top] at h
  have hcompare := average_ball_le_mul_average_ball_of_subset volume z c
    (by positivity : 0 < R / 4) hsub hi
    (Eventually.of_forall fun x => weakTangentialEnergyDensity_nonneg hu P x)
  have hratio : R / (R / 4) = (4 : ℝ) := by field_simp [hR.ne']
  rw [finrank_euclideanSpace_fin, hratio] at hcompare
  norm_num only [show (4 : ℝ) ^ 4 = 256 by norm_num] at hcompare
  have hscaled := mul_le_mul_of_nonneg_left (havg.trans hcompare) (sq_nonneg R)
  have hcancel : R ^ 2 * (16 / (81 * R ^ 2)) = (16 / 81 : ℝ) := by
    field_simp [hR.ne']
  rw [hcancel] at hscaled
  have hscore := sq_mul_tangential_average_le_weakSymmetryEnergy hu P c hsource
  change (1 / 1296 : ℝ) ≤ weakSymmetryEnergy hu P c R
  dsimp only [T] at hscaled
  nlinarith only [hscaled, hscore]

/-- At every axial center the actual cylindrical cone fails rank-two
quantitative symmetry below this fixed positive tolerance. -/
theorem not_isQuantitativelySymmetric_cylindricalNormalize
    {a b S t R ε : ℝ} (hε : ε ≤ 1 / 1296) :
    ¬ IsQuantitativelySymmetric
      (fun j => MemW1pWitness.constantAxialExtension
        (normalizeCoordinateWitness (by norm_num : 3 ≤ 3) S j) a b)
      2 ε (EuclideanSpace.single 0 t) R := by
  rintro ⟨hR, hsource, P, hP, hscore⟩
  have hbound := one_div_le_weakSymmetryEnergy_cylindricalNormalize P
    hP.ge hR hsource
  exact (hbound.trans_lt hscore).not_ge hε

/-- The axial segment of the genuine finite cylinder lies in its rank-one
quantitative stratum. The cutoff tests retain the actual cylinder witness. -/
theorem axisSegment_subset_quantitativeStratum_cylindricalNormalize
    {ε : ℝ} (hε : ε ≤ 1 / 1296) :
    (fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 4))) ''
      Icc (-(1 / 4 : ℝ)) (1 / 4) ⊆
    quantitativeStratum
      (fun j => MemW1pWitness.constantAxialExtension
        (normalizeCoordinateWitness (by norm_num : 3 ≤ 3) (20 : ℝ) j) (-20) 20) (ball 0 1) 1 ε := by
  rintro x ⟨t, ht, rfl⟩
  refine ⟨?_, ?_⟩
  · simp only [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs]
    exact (abs_le.mpr ht).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
  · intro r _ _
    exact not_isQuantitativelySymmetric_cylindricalNormalize hε

/-- All the positive scales tested at this segment are genuinely contained in
the finite cylinder; the stratum inclusion is not caused by a source failure. -/
theorem ball_axis_subset_cylindricalNormalize_source
    {t R : ℝ} (ht : t ∈ Icc (-(1 / 4 : ℝ)) (1 / 4))
    (hR : R < 1) :
    ball (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 4)) R ⊆
      (EuclideanSpace.finSuccEquivProd 3) ⁻¹'
        (Ioo (-20 : ℝ) 20 ×ˢ ball (0 : EuclideanSpace ℝ (Fin 3)) 20) := by
  intro x hx
  have hc : ‖(EuclideanSpace.single 0 t : CylinderSpace)‖ ≤ 1 / 4 := by
    simpa only [PiLp.norm_single, Real.norm_eq_abs] using abs_le.mpr ht
  have hxnorm : ‖x‖ < 2 := by
    have htri := dist_triangle x (EuclideanSpace.single 0 t) 0
    rw [dist_zero_right, dist_zero_right] at htri
    have hdist : dist x (EuclideanSpace.single 0 t) < R := hx
    linarith only [htri, hdist, hc, hR]
  have hx0 : |x 0| < 20 := by
    have hcoord : |x 0| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    linarith only [hcoord, hxnorm]
  change x 0 ∈ Ioo (-20 : ℝ) 20 ∧
    (EuclideanSpace.finSuccEquivProd 3 x).2 ∈ ball 0 20
  exact ⟨abs_lt.mp hx0, mem_ball_zero_iff.mpr
    ((cylindrical_tail_norm_le x).trans_lt (hxnorm.trans (by norm_num)))⟩

end DeGiorgi
end
