/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralSubdirectAction
import RicciFlow.EtaSignature.TetrahedralInverseLinkEta

/-! # Exact eta and internal certificates for arbitrary subdirect tetrahedral actions

The geometric quotient and its weights use classical finite instances. The
existing normalized-model evaluator remains the executable arithmetic result;
no algorithm for discovering arbitrary subgroup membership is asserted.
-/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect
open scoped Matrix

variable (m : ℕ) [NeZero m]
  (H : Subgroup (Multiplicative (ZMod (6 * m)) × BinaryTetrahedral.Group))
  (hleft : Function.Surjective (Prod.fst ∘ H.subtype))
  (hright : Function.Surjective (Prod.snd ∘ H.subtype)) (hproper : H ≠ ⊤)

include hleft hright hproper in
/-- Positive matrix transport preserves the intrinsic defect at all proper subdirect parameters. -/
theorem cotangentDefect_tetrahedralSubdirect_eq :
    cotangentDefect (tetrahedralSubgroupAction m H) =
      cotangentDefect (tetrahedralCubicLinkAction m) := by
  obtain ⟨e, P, hP, hp, hmat, _⟩ :=
    exists_tetrahedralSubdirect_matrix_conjugacy m H hleft hright hproper
  exact cotangentDefect_eq_of_pos_conjugacy _ _ e P hP hp hmat

private theorem cubic_torusPower (hm : Odd m) (h3 : 3 ∣ m)
    (g : BinaryTetrahedral.CubicLink.Effective m) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (tetrahedralCubicLinkAction m g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ (2 * m + 1)) * Pᵀ := by
  obtain ⟨n, rfl⟩ := h3
  have hn0 : n ≠ 0 := by intro h; exact NeZero.ne (3 * n) (by rw [h, Nat.mul_zero])
  let : NeZero n := ⟨hn0⟩
  have hn : Odd n := (Nat.odd_mul.mp hm).2
  obtain ⟨z, P, hP, hp, hmat⟩ := exists_tetrahedralLinkFamily_torusPower n hn
    (BinaryTetrahedral.CubicLink.effectiveFamilyEquiv n g)
  rw [tetrahedralCubicLinkAction_family] at hmat
  exact ⟨z, P, hP, hp, by simpa only [show 2 * (3 * n) + 1 = 6 * n + 1 by omega] using hmat⟩

include hleft hright hproper in
/-- Every actual effective matrix has the uniform positive torus normal form. -/
theorem exists_tetrahedralSubdirect_torusPower (hm : Odd m) (h3 : 3 ∣ m)
    (g : TetrahedralEffective m H) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (tetrahedralSubgroupAction m H g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ (2 * m + 1)) * Pᵀ := by
  obtain ⟨e, P, hP, hp, hmat, _⟩ :=
    exists_tetrahedralSubdirect_matrix_conjugacy m H hleft hright hproper
  obtain ⟨z, R, hR, hr, hnormal⟩ := cubic_torusPower m hm h3 (e g)
  refine ⟨z, P * R, ?_, ?_, ?_⟩
  · calc
      _ = Rᵀ * (Pᵀ * P) * R := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hP, Matrix.mul_one, hR]
  · rw [Matrix.det_mul, hp, hr, one_mul]
  · rw [hmat, hnormal]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Uniform residue data on the actual quotient; its finite instances are classical. -/
noncomputable def tetrahedralSubdirectWeights (hm : Odd m) (h3 : 3 ∣ m) :
    CyclicWeights (TetrahedralEffective m H) :=
  uniformCyclicWeights (TetrahedralEffective m H) (dvd_of_eq (by
    simpa only [Nat.card_eq_fintype_card] using
      tetrahedralEffective_card m H hleft hright hproper))
    (tetrahedralInverseLinkUnit m hm h3)

/-- Generator and positive matrix certificates come from actual normal forms. -/
noncomputable def tetrahedralSubdirectCertificates (hm : Odd m) (h3 : 3 ∣ m) :
    CyclicCertificates (tetrahedralSubgroupAction m H)
      (tetrahedralSubdirectWeights m H hleft hright hproper hm h3) :=
  uniformTorusCertificates _ (tetrahedralSubdirectAction_free m H hleft hright hproper hm h3)
    _ (tetrahedralInverseLinkUnit m hm h3) (by push_cast; rfl)
    (exists_tetrahedralSubdirect_torusPower m H hleft hright hproper hm h3)

include hleft hright hproper in
/-- The arbitrary-subgroup defect equals the existing executable normalized-model evaluator. -/
theorem cotangentDefect_tetrahedralSubdirect_eq_evaluator (hm : Odd m) (h3 : 3 ∣ m) :
    cotangentDefect (tetrahedralSubgroupAction m H) =
      (tetrahedralInverseLinkEta m hm h3 : ℝ) := by
  rw [cotangentDefect_tetrahedralSubdirect_eq m H hleft hright hproper,
    ← cotangentDefect_tetrahedralInverseLink_eq, ← tetrahedralInverseLinkEta_eq_cotangentDefect]

/-- The actual quotient's certificate evaluation equals the executable result. -/
theorem rationalEta_tetrahedralSubdirectWeights (hm : Odd m) (h3 : 3 ∣ m) :
    rationalEta (tetrahedralSubdirectWeights m H hleft hright hproper hm h3) =
      tetrahedralInverseLinkEta m hm h3 := by
  have h := rationalEta_eq_cotangentDefect _ _
    (tetrahedralSubdirectCertificates m H hleft hright hproper hm h3)
  rw [cotangentDefect_tetrahedralSubdirect_eq_evaluator m H hleft hright hproper hm h3] at h
  exact_mod_cast h

include hleft hright hproper in
/-- The closed rational value holds for every free subdirect group in this ambient model. -/
theorem cotangentDefect_tetrahedralSubdirect_closedFormula (hm : Odd m) (h3 : 3 ∣ m) :
    cotangentDefect (tetrahedralSubgroupAction m H) =
      ((1 - (m : ℚ) / 18 - 1 / (36 * (m : ℚ))) : ℚ) := by
  rw [cotangentDefect_tetrahedralSubdirect_eq_evaluator m H hleft hright hproper hm h3,
    tetrahedralInverseLinkEta_closedFormula]

end RicciFlow.EtaSignature
