/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticRoundDistances

/-! # A finite distance pattern separating different round cylinder radii

Four equally spaced points along a great circle have side length half
the two diagonal lengths. On a much larger cylinder the configuration
would lie in a region whose chord and intrinsic distances are very close.
The Hilbert space quadrilateral inequality rules this out quantitatively.
-/
open Set Real Metric MeasureTheory
open scoped RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd
noncomputable section

private theorem hilbert_quad {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b c d : V) : dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h : 0 ≤ ⟪a - b + c - d, a - b + c - d⟫ := real_inner_self_nonneg
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq,
    inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_comm] at *
  linarith

private theorem chord_quad (t : Iio (0 : ℝ)) (a b c d : RoundCylinder) :
    cylinderChordSq t a c + cylinderChordSq t b d ≤
      cylinderChordSq t a b + cylinderChordSq t b c +
        cylinderChordSq t c d + cylinderChordSq t d a := by
  have hs := mul_le_mul_of_nonneg_left
    (hilbert_quad (a.1 : Euc 4) (b.1 : Euc 4) (c.1 : Euc 4) (d.1 : Euc 4))
    (sq_nonneg (sliceRadius t))
  have hz := hilbert_quad a.2 b.2 c.2 d.2
  simp only [Real.dist_eq, sq_abs] at hz
  unfold cylinderChordSq
  linarith only [hs, hz]

/-- A quantitative obstruction for a larger cylinder. All tolerances
are open, as needed when transferring the finite sample via couplings. -/
theorem no_square_of_small_diameter (t : Iio (0 : ℝ)) {L : ℝ} (hL : 0 < L)
    (hR : 2 * L ≤ sliceRadius t) (a b c d : RoundCylinder)
    (hab : |roundCylinderLength t a b - L / 2| < L / 100)
    (hbc : |roundCylinderLength t b c - L / 2| < L / 100)
    (hcd : |roundCylinderLength t c d - L / 2| < L / 100)
    (hda : |roundCylinderLength t d a - L / 2| < L / 100)
    (hac : |roundCylinderLength t a c - L| < L / 100)
    (hbd : |roundCylinderLength t b d - L| < L / 100) : False := by
  have hu (p q : RoundCylinder) (h : |roundCylinderLength t p q - L / 2| < L / 100) :
      cylinderChordSq t p q ≤ (51 / 100 * L) ^ 2 := by
    apply (cylinderChordSq_le_intrinsic t p q).trans
    apply pow_le_pow_left₀ (show 0 ≤ roundCylinderLength t p q from ENNReal.toReal_nonneg) _ 2
    linarith [(abs_lt.mp h).2]
  have hl (p q : RoundCylinder) (h : |roundCylinderLength t p q - L| < L / 100) :
      (9/10)^2 * (99/100 * L)^2 ≤ cylinderChordSq t p q := by
    apply le_trans _ (intrinsic_le_chordSq_locally t p q (by linarith [(abs_lt.mp h).2]))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith [(abs_lt.mp h).1]
  nlinarith [chord_quad t a b c d, hu _ _ hab, hu _ _ hbc, hu _ _ hcd, hu _ _ hda,
    hl _ _ hac, hl _ _ hbd, sq_pos_of_pos hL]

private theorem horizontal_length (t : Iio (0 : ℝ)) (p q : RoundLink) :
    roundCylinderLength t (p,0) (q,0) = sliceRadius t * sphereAngle p q := by
  apply (sq_eq_sq₀ (show 0 ≤ roundCylinderLength t (p,0) (q,0) from ENNReal.toReal_nonneg)
    (mul_nonneg (sliceRadius_pos t).le (Real.arccos_nonneg _))).mp
  simpa [sphereAngle] using roundCylinderLength_sq t (p,0) (q,0)

/-- The exact four sides and two diagonals of the equatorial square on
the native unquotiented round cylinder. -/
theorem exists_great_circle_square (t : Iio (0 : ℝ)) :
    ∃ a b c d : RoundCylinder,
      roundCylinderLength t a b = sliceRadius t * π / 2 ∧
      roundCylinderLength t b c = sliceRadius t * π / 2 ∧
      roundCylinderLength t c d = sliceRadius t * π / 2 ∧
      roundCylinderLength t d a = sliceRadius t * π / 2 ∧
      roundCylinderLength t a c = sliceRadius t * π ∧
      roundCylinderLength t b d = sliceRadius t * π := by
  let e (i : Fin 4) : Euc 4 := EuclideanSpace.single i (1 : ℝ)
  let P (i : Fin 4) : RoundLink := ⟨e i, by simp [e]⟩
  let a := P 0
  let b := P 1
  refine ⟨(a,0), (b,0), (-a,0), (-b,0), ?_⟩
  have hab : ⟪(a : Euc 4), (b : Euc 4)⟫ = 0 := by
    simp [a, b, P, e, EuclideanSpace.inner_single_left]
  have hba : ⟪(b : Euc 4), (a : Euc 4)⟫ = 0 := (real_inner_comm ..).trans hab
  have haa : ⟪(a : Euc 4), (a : Euc 4)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere a]; norm_num
  have hbb : ⟪(b : Euc 4), (b : Euc 4)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere b]; norm_num
  have hne (p : RoundLink) : ((-p : RoundLink) : Euc 4) = -(p : Euc 4) := rfl
  simp only [horizontal_length, sphereAngle, hne, inner_neg_left, inner_neg_right,
    hab, hba, haa, hbb, neg_zero, Real.arccos_zero, Real.arccos_neg_one]
  simp [mul_div_assoc]

end
end BryantBlueprint.SphericalEnd
