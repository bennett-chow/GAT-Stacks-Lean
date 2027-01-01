/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.TetrahedralInverseLinkConjugacy
import RicciFlow.EtaSignature.PositiveConjugacy
import RicciFlow.EtaSignature.TetrahedralLinkFamilyClosedFormula

/-! # Certificates and exact eta for the inverse cubic tetrahedral link -/

namespace RicciFlow.EtaSignature

open BinaryTetrahedral.CubicInverseLink IndexTheory.SphericalCotangentDefect
open scoped Matrix

private theorem inverse_weight_mul (m : ℕ) (hm : Odd m) (h3 : 3 ∣ m) :
    (2 * m + 1 : ZMod (24 * m)) * (10 * m + 1) = 1 := by
  obtain ⟨n, rfl⟩ := h3
  obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hm).2
  have he : (2 * (3 * n) + 1) * (10 * (3 * n) + 1) =
      1 + (24 * (3 * n)) * (5 * k + 3) := by rw [hk]; ring
  calc
    _ = (((2 * (3 * n) + 1) * (10 * (3 * n) + 1) : ℕ) : ZMod (24 * (3 * n))) := by
      push_cast
      rfl
    _ = 1 := by
      rw [he]
      push_cast
      rw [show (24 : ZMod (24 * (3 * n))) * (3 * n) = 0 by
        exact_mod_cast ZMod.natCast_self (24 * (3 * n))]
      ring

/-- The oriented residue `2m+1` has explicit inverse `10m+1` modulo the effective order. -/
def tetrahedralInverseLinkUnit (m : ℕ) (hm : Odd m) (h3 : 3 ∣ m) : (ZMod (24 * m))ˣ :=
  ⟨2 * m + 1, 10 * m + 1, inverse_weight_mul m hm h3,
    (mul_comm _ _).trans (inverse_weight_mul m hm h3)⟩

/-- Computable weights on distinct cyclic subgroups of the actual inverse-linked quotient. -/
def tetrahedralInverseLinkWeights (m : ℕ) [NeZero m] (hm : Odd m) (h3 : 3 ∣ m) :
    CyclicWeights (Effective m) :=
  uniformCyclicWeights (Effective m) (dvd_of_eq (by
    simpa only [Nat.card_eq_fintype_card] using effective_card m))
    (tetrahedralInverseLinkUnit m hm h3)

/-- Actual positive frames transport the uniform exponent from the accepted normalized family. -/
theorem exists_tetrahedralInverseLink_torusPower (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : 3 ∣ m) (g : Effective m) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ), Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (tetrahedralInverseLinkAction m g).toLinearEquiv.toLinearMap =
        P * torusMatrix z (z ^ (2 * m + 1)) * Pᵀ := by
  obtain ⟨n, rfl⟩ := h3
  have hn0 : n ≠ 0 := by intro h; exact NeZero.ne (3 * n) (by rw [h, Nat.mul_zero])
  let : NeZero n := ⟨hn0⟩
  have hn : Odd n := (Nat.odd_mul.mp hm).2
  obtain ⟨z, P, hP, hp, hmat⟩ := exists_tetrahedralLinkFamily_torusPower n hn
    (BinaryTetrahedral.CubicLink.effectiveFamilyEquiv n (effectiveEquiv (3 * n) g))
  rw [tetrahedralCubicLinkAction_family] at hmat
  let F := standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap
  have hF : Fᵀ * F = 1 := standardMatrix_quaternionSwapFrame_orthogonal
  have hFF : F * Fᵀ = 1 := mul_eq_one_comm.mp hF
  refine ⟨z, Fᵀ * P, ?_, ?_, ?_⟩
  · calc
      _ = Pᵀ * (F * Fᵀ) * P := by simp only [Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hFF, Matrix.mul_one, hP]
  · rw [Matrix.det_mul, Matrix.det_transpose, det_standardMatrix,
      det_quaternionSwapFrame, hp, one_mul]
  · rw [tetrahedralInverseLinkAction_matrix, hmat, show 2 * (3 * n) + 1 = 6 * n + 1 by omega]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, F]

/-- Internally constructed oriented generator/matrix certificates.
No eta conclusion is an input. -/
noncomputable def tetrahedralInverseLinkCertificates (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : 3 ∣ m) :
    CyclicCertificates (tetrahedralInverseLinkAction m) (tetrahedralInverseLinkWeights m hm h3) :=
  uniformTorusCertificates _ (tetrahedralInverseLinkAction_free m hm h3) _
    (tetrahedralInverseLinkUnit m hm h3) (by push_cast; rfl)
    (exists_tetrahedralInverseLink_torusPower m hm h3)

/-- The canonical rational evaluator executes on the actual inverse-linked quotient. -/
def tetrahedralInverseLinkEta (m : ℕ) [NeZero m] (hm : Odd m) (h3 : 3 ∣ m) : ℚ :=
  rationalEta (tetrahedralInverseLinkWeights m hm h3)

/-- The canonical evaluator agrees with the independently defined intrinsic matrix defect. -/
theorem tetrahedralInverseLinkEta_eq_cotangentDefect (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : 3 ∣ m) :
    (tetrahedralInverseLinkEta m hm h3 : ℝ) = cotangentDefect (tetrahedralInverseLinkAction m) :=
  rationalEta_eq_cotangentDefect _ _ (tetrahedralInverseLinkCertificates m hm h3)

/-- Positive conjugacy preserves intrinsic defect even at the nonfree parameters. -/
theorem cotangentDefect_tetrahedralInverseLink_eq (m : ℕ) [NeZero m] :
    cotangentDefect (tetrahedralInverseLinkAction m) =
      cotangentDefect (tetrahedralCubicLinkAction m) := by
  apply cotangentDefect_eq_of_pos_conjugacy _ _ (effectiveEquiv m)
    (standardMatrix quaternionSwapFrame.toLinearEquiv.toLinearMap)ᵀ
  · rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp standardMatrix_quaternionSwapFrame_orthogonal
  · rw [Matrix.det_transpose, det_standardMatrix, det_quaternionSwapFrame]
  · intro g
    simpa only [Matrix.transpose_transpose] using tetrahedralInverseLinkAction_matrix m g

/-- At `m=3n`, positive transport identifies the two actual canonical evaluators. -/
theorem tetrahedralInverseLinkEta_eq_family (n : ℕ) [NeZero n] (hn : Odd n) :
    tetrahedralInverseLinkEta (3 * n) ((by decide : Odd 3).mul hn) (dvd_mul_right 3 n) =
      tetrahedralLinkFamilyEta n hn := by
  have h := tetrahedralInverseLinkEta_eq_cotangentDefect (3 * n)
    ((by decide : Odd 3).mul hn) (dvd_mul_right 3 n)
  rw [cotangentDefect_tetrahedralInverseLink_eq] at h
  have ha : (tetrahedralLinkFamilyAction n).comp
      (BinaryTetrahedral.CubicLink.effectiveFamilyEquiv n).toMonoidHom =
        tetrahedralCubicLinkAction (3 * n) := by
    apply MonoidHom.ext
    intro g
    exact tetrahedralCubicLinkAction_family n g
  rw [← ha, cotangentDefect_comp_equiv, ← tetrahedralLinkFamilyEta_eq_cotangentDefect n hn] at h
  exact_mod_cast h

/-- The inverse-character presentation has the same positive spectral eta formula. -/
theorem tetrahedralInverseLinkEta_closedFormula (m : ℕ) [NeZero m]
    (hm : Odd m) (h3 : 3 ∣ m) :
    tetrahedralInverseLinkEta m hm h3 = 1 - (m : ℚ) / 18 - 1 / (36 * (m : ℚ)) := by
  obtain ⟨n, rfl⟩ := h3
  have hn0 : n ≠ 0 := by intro h; exact NeZero.ne (3 * n) (by rw [h, Nat.mul_zero])
  let : NeZero n := ⟨hn0⟩
  have hn : Odd n := (Nat.odd_mul.mp hm).2
  rw [tetrahedralInverseLinkEta_eq_family n hn, tetrahedralLinkFamilyEta_closedFormula n hn]
  push_cast
  ring

end RicciFlow.EtaSignature
