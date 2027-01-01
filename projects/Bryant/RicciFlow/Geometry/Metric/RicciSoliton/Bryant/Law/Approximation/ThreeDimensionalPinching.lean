/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Curvature

/-! # Stability of curvature reconstruction in three dimensions

In a three-dimensional orthonormal frame, componentwise closeness of Ricci to
a multiple of the identity implies componentwise closeness of the full curvature
tensor to constant curvature. We apply the pinned library's algebraic identity.
-/

open DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint

private theorem delta3_mem (i j : Fin 3) : 0 ≤ delta3 i j ∧ delta3 i j ≤ 1 := by
  unfold delta3
  split <;> norm_num

/-- Quantitative form of the dimension-three Ricci reconstruction formula. -/
theorem riemann3_pinching_of_ricci_pinching
    {R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hs : AlgebraicCurvatureSymmetries3 R)
    {κ d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i j, |standardRicci3 R i j - 2 * κ * delta3 i j| ≤ d) (i j k l : Fin 3) :
    |R i j k l - κ*(delta3 i k * delta3 j l - delta3 i l * delta3 j k)| ≤ 6*d := by
  let E u v := standardRicci3 R u v - 2*κ*delta3 u v
  let P := delta3 i k * delta3 j l - delta3 i l * delta3 j k
  have hdg (u) : E u u = standardRicci3 R u u - 2*κ := by simp [E, delta3]
  have htr : standardScalar3 R = 6*κ + (E 0 0 + E 1 1 + E 2 2) := by
    rw [hdg, hdg, hdg]; unfold standardScalar3; ring
  have hsum : |E 0 0 + E 1 1 + E 2 2| ≤ 3*d := by
    have h₁ := abs_add_le (E 0 0) (E 1 1)
    have h₂ := abs_add_le (E 0 0 + E 1 1) (E 2 2)
    linarith only [h₁, h₂, show |E 0 0| ≤ _ from h 0 0, show |E 1 1| ≤ _ from h 1 1,
      show |E 2 2| ≤ _ from h 2 2]
  have hp (u v a b) : 0 ≤ delta3 u v * delta3 a b ∧ delta3 u v * delta3 a b ≤ 1 :=
    ⟨mul_nonneg (delta3_mem ..).1 (delta3_mem ..).1,
      (mul_le_mul (delta3_mem ..).2 (delta3_mem ..).2 (delta3_mem ..).1 zero_le_one).trans_eq
        (one_mul 1)⟩
  have hP : |P| ≤ 1 := abs_le.mpr ⟨by
    dsimp only [P]; linarith only [(hp i k j l).1, (hp i l j k).2], by
    dsimp only [P]; linarith only [(hp i k j l).2, (hp i l j k).1]⟩
  have he (u v a b) : |delta3 u v * E a b| ≤ d := by
    rw [abs_mul, abs_of_nonneg (delta3_mem ..).1]
    exact (mul_le_mul (delta3_mem ..).2 (h a b) (abs_nonneg _) zero_le_one).trans_eq (one_mul d)
  have H (u v) : standardRicci3 R u v = 2*κ*delta3 u v + E u v := by dsimp only [E]; ring
  let S := E 0 0 + E 1 1 + E 2 2
  have hrem : R i j k l - κ*P = delta3 i k * E j l - delta3 i l * E j k -
      delta3 j k * E i l + delta3 j l * E i k - 1/2*S*P := by
    rw [standardRiemannFromRicci3D_of_algebraic_curvature_symmetries hs]
    unfold standardRiemannFromRicciRhs3
    rw [htr, H j l, H j k, H i l, H i k]
    dsimp only [P, S]
    ring
  have hsP : |1/2*S*P| ≤ 3*d/2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
    have ha := mul_le_mul hsum hP (abs_nonneg P) (by positivity)
    change |S| * |P| ≤ _ at ha
    linarith only [ha]
  change |R i j k l - κ*P| ≤ _
  rw [hrem]
  rcases abs_le.mp (he i k j l) with ⟨a₁,b₁⟩
  rcases abs_le.mp (he i l j k) with ⟨a₂,b₂⟩
  rcases abs_le.mp (he j k i l) with ⟨a₃,b₃⟩
  rcases abs_le.mp (he j l i k) with ⟨a₄,b₄⟩
  rcases abs_le.mp hsP with ⟨a₅,b₅⟩
  apply abs_le.mpr
  constructor <;> linarith

end BryantBlueprint
