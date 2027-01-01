/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.NormalForm
import RicciFlow.EtaSignature.CyclicEvaluation
import RicciFlow.NumberTheory.ZMod.CircleRoots

/-! # Fixed cyclic weights for faithful right quaternion actions

The arithmetic weights are all `-1`. Only the positive frames and cyclic
identifications use classical choice; no real arithmetic enters the evaluator.
-/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect IndexTheory.TwoSidedChar IndexTheory.SU2Character
open scoped Matrix Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private theorem right_normal (u : unitary ℍ) :
    ∃ (z : Circle) (P : Matrix (Fin 4) (Fin 4) ℝ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧
      standardMatrix (quaternionRightAction u).toLinearEquiv.toLinearMap =
        P * torusMatrix z z⁻¹ * Pᵀ := by
  obtain ⟨v, hv, hmul⟩ := Quaternion.exists_unit_intertwiner_normal (u : ℍ)
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hvi : Quaternion.normSq v⁻¹ = 1 := by rw [map_inv₀, hv, inv_one]
  let β : Circle := ⟨⟨(u : ℍ).re, imNorm (u : ℍ)⟩, by
    change (⟨(u : ℍ).re, imNorm (u : ℍ)⟩ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm]
    norm_num only [Complex.normSq_apply, one_pow]
    have hn := normSq_eq_one_of_mem_unitary u.property
    rw [Quaternion.normSq_def'] at hn
    nlinarith [imNorm_sq (u : ℍ)]⟩
  let P := rightConjMulMatrix v⁻¹
  have hP : Pᵀ * P = 1 := rightConjMulMatrix_transpose_mul hvi
  have hQ : rightConjMulMatrix v * P = 1 := by
    change rightConjMulMatrix v * rightConjMulMatrix v⁻¹ = 1
    rw [← rightConjMulMatrix_mul, mul_inv_cancel₀ hv0, rightConjMulMatrix_one]
  have ht : Pᵀ = rightConjMulMatrix v := by
    calc Pᵀ = Pᵀ * (P * rightConjMulMatrix v) := by
           rw [mul_eq_one_comm.mp hQ, Matrix.mul_one]
      _ = rightConjMulMatrix v := by rw [← Matrix.mul_assoc, hP, Matrix.one_mul]
  have hn : rightConjMulMatrix (⟨(u : ℍ).re, imNorm (u : ℍ), 0, 0⟩ : ℍ) =
      torusMatrix β⁻¹ β := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rightConjMulMatrix, torusMatrix, Matrix.of_apply,
        Circle.coe_inv_eq_conj, Complex.conj_re,
        Complex.conj_im]
      <;> simp [β]
  refine ⟨β⁻¹, P, hP, ?_, ?_⟩
  · rw [det_rightConjMulMatrix, hvi, one_pow]
  · rw [inv_inv, ← hn, ht, standardMatrix_quaternionRightAction]
    change rightConjMulMatrix _ = rightConjMulMatrix v⁻¹ * _ * _
    rw [← rightConjMulMatrix_mul, ← rightConjMulMatrix_mul]
    congr 1
    rw [mul_assoc, ← hmul, ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]

private noncomputable def matrixHom {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) : G →* Matrix (Fin 4) (Fin 4) ℝ where
  toFun g := standardMatrix (ρ g).toLinearEquiv.toLinearMap
  map_one' := by
    rw [map_one]
    change standardMatrix (1 : E4 →ₗ[ℝ] E4) = 1
    simp [standardMatrix]
  map_mul' g h := by
    rw [map_mul]
    change standardMatrix ((ρ g).toLinearEquiv.toLinearMap *
      (ρ h).toLinearEquiv.toLinearMap) = _
    exact LinearMap.toMatrix_mul _ _ _

private theorem matrix_conj_pow (P T : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : Pᵀ * P = 1) (n : ℕ) : (P * T * Pᵀ) ^ n = P * T ^ n * Pᵀ := by
  induction n with
  | zero => simp [mul_eq_one_comm.mp hP]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul]

private theorem matrix_eq_residue {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) (H : Subgroup G) {d : ℕ} [NeZero d]
    (φ : Multiplicative (ZMod d) ≃* H) (z w : Circle)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : Pᵀ * P = 1)
    (hmat : standardMatrix (ρ (φ (Multiplicative.ofAdd 1))).toLinearEquiv.toLinearMap =
      P * torusMatrix z w * Pᵀ) (k : Multiplicative (ZMod d)) :
    standardMatrix (ρ (φ k)).toLinearEquiv.toLinearMap =
      P * torusMatrix (z ^ k.toAdd.val) (w ^ k.toAdd.val) * Pᵀ := by
  let f := (matrixHom ρ).comp (H.subtype.comp φ.toMonoidHom)
  have hk : k = (Multiplicative.ofAdd (1 : ZMod d)) ^ k.toAdd.val := by
    rw [← ofAdd_nsmul]
    simp
  change f k = _
  conv_lhs => rw [hk, map_pow]
  change (standardMatrix (ρ (φ (Multiplicative.ofAdd 1))).toLinearEquiv.toLinearMap) ^ _ = _
  rw [hmat, matrix_conj_pow P _ hP, ← torusMatrix_pow]

private theorem circle_powers_eq_one {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) (H : Subgroup G) {d : ℕ} [NeZero d]
    (φ : Multiplicative (ZMod d) ≃* H) (z w : Circle)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : Pᵀ * P = 1)
    (hmat : standardMatrix (ρ (φ (Multiplicative.ofAdd 1))).toLinearEquiv.toLinearMap =
      P * torusMatrix z w * Pᵀ) : z ^ d = 1 ∧ w ^ d = 1 := by
  let f := (matrixHom ρ).comp (H.subtype.comp φ.toMonoidHom)
  have hg : (Multiplicative.ofAdd (1 : ZMod d)) ^ d = 1 := by
    rw [← ofAdd_nsmul]
    simp
  have hpow : (P * torusMatrix z w * Pᵀ) ^ d = 1 := by
    change f (Multiplicative.ofAdd 1) = _ at hmat
    rw [← hmat, ← map_pow, hg, map_one]
  rw [matrix_conj_pow P _ hP, ← torusMatrix_pow] at hpow
  have h := congrArg (fun M => Pᵀ * M * P) hpow
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P, hP, Matrix.one_mul,
    Matrix.mul_one] at h
  exact (torusMatrix_eq_one_iff _ _).mp h

private theorem matrix_eq_weights {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4)) (H : Subgroup G) {d : ℕ} [NeZero d]
    (φ : Multiplicative (ZMod d) ≃* H) (a b : ZMod d)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : Pᵀ * P = 1)
    (hmat : standardMatrix (ρ (φ (Multiplicative.ofAdd 1))).toLinearEquiv.toLinearMap =
      P * torusMatrix (ZMod.toCircle a) (ZMod.toCircle b) * Pᵀ)
    (k : Multiplicative (ZMod d)) :
    standardMatrix (ρ (φ k)).toLinearEquiv.toLinearMap =
      P * torusMatrix (ZMod.toCircle (a * k.toAdd)) (ZMod.toCircle (b * k.toAdd)) * Pᵀ := by
  rw [matrix_eq_residue ρ H φ _ _ P hP hmat k]
  simp only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  rw [mul_comm k.toAdd a, mul_comm k.toAdd b]

private theorem right_certificate_of_equiv {G : Type*} [Group G]
    (π : G →* unitary ℍ) (hπ : Function.Injective π)
    (H : Subgroup G) {d : ℕ} [NeZero d] (φ : Multiplicative (ZMod d) ≃* H) :
    Nonempty (CyclicRestrictionCertificate (quaternionRightAction.comp π) H d (-1)) := by
  let ρ := quaternionRightAction.comp π
  obtain ⟨z, P, hP, hp, hmat⟩ := right_normal (π (φ (Multiplicative.ofAdd 1)))
  obtain ⟨hz, _⟩ := circle_powers_eq_one ρ H φ z z⁻¹ P hP hmat
  obtain ⟨a, rfl⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one z hz
  have hm : standardMatrix (ρ (φ (Multiplicative.ofAdd 1))).toLinearEquiv.toLinearMap =
      P * torusMatrix (ZMod.toCircle a) (ZMod.toCircle (-a)) * Pᵀ := by
    simpa only [ρ, MonoidHom.comp_apply, AddChar.map_neg_eq_inv] using hmat
  have ha : IsUnit a := by
    apply IsLeftRegular.isUnit_of_finite
    intro x y hxy
    change a * x = a * y at hxy
    have hzero : a * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    have hm1 := matrix_eq_weights ρ H φ a (-a) P hP hm
      (Multiplicative.ofAdd (x - y))
    have hm2 : standardMatrix (ρ (φ (Multiplicative.ofAdd (x-y)))).toLinearEquiv.toLinearMap =
        1 := by
      simpa [neg_mul, hzero, mul_eq_one_comm.mp hP] using hm1
    have he : (π (φ (Multiplicative.ofAdd (x-y))) : ℍ) = 1 := by
      simp only [ρ, MonoidHom.comp_apply, standardMatrix_quaternionRightAction] at hm2
      apply Quaternion.ext
      · simpa [rightConjMulMatrix] using congrArg (fun M => M 0 0) hm2
      · simpa [rightConjMulMatrix] using congrArg (fun M => M 0 1) hm2
      · simpa [rightConjMulMatrix] using congrArg (fun M => M 0 2) hm2
      · simpa [rightConjMulMatrix] using congrArg (fun M => M 0 3) hm2
    have he' : π (φ (Multiplicative.ofAdd (x-y))) = π 1 := by
      apply Subtype.ext
      simpa using he
    have he'' : φ (Multiplicative.ofAdd (x-y)) = φ 1 := by
      apply Subtype.ext
      simpa using hπ he'
    exact sub_eq_zero.mp (congrArg Multiplicative.toAdd (φ.injective he''))
  obtain ⟨a, rfl⟩ := ha
  refine ⟨{
    equiv := (LinearEquiv.smulOfUnit (M := ZMod d) a⁻¹).toAddEquiv
      |>.toMultiplicative.trans φ
    frame := P
    orthogonal := hP
    positive := hp
    generator_eq := ?_ }⟩
  change standardMatrix (ρ (φ (Multiplicative.ofAdd
    ((a⁻¹ : (ZMod d)ˣ).val * 1)))).toLinearEquiv.toLinearMap = _
  rw [mul_one, matrix_eq_weights ρ H φ a.val (-a.val) P hP hm]
  change P * torusMatrix (ZMod.toCircle (a.val * (a⁻¹ : (ZMod d)ˣ).val))
    (ZMod.toCircle (-a.val * (a⁻¹ : (ZMod d)ˣ).val)) * Pᵀ =
      P * standardMatrix (torusIsometry (ZMod.toCircle 1)
        (ZMod.toCircle ((-1 : ZMod d) * 1))).toLinearEquiv.toLinearMap * Pᵀ
  rw [standardMatrix_torusIsometry]
  simp only [neg_mul, Units.mul_inv, mul_one]

/-- Every finite cyclic restriction of a faithful right quaternion action admits
an oriented certificate with the explicitly fixed weight `-1`. -/
theorem exists_rightQuaternionCertificate {G : Type*} [Group G]
    (π : G →* unitary ℍ) (hπ : Function.Injective π)
    (H : Subgroup G) [Finite H] [IsCyclic H] :
    Nonempty (CyclicRestrictionCertificate (quaternionRightAction.comp π)
      H (Nat.card H) (-1)) :=
  right_certificate_of_equiv π hπ H (zmodCyclicMulEquiv inferInstance)

/-- Executable weights for every faithful right quaternion action of `G`. -/
def rightQuaternionWeights (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    CyclicWeights G := fun _ _ => -1

/-- Positive generator certificates for the fixed executable right-action weights. -/
noncomputable def rightQuaternionCertificates {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (π : G →* unitary ℍ) (hπ : Function.Injective π) :
    CyclicCertificates (quaternionRightAction.comp π) (rightQuaternionWeights G) := by
  classical
  intro s hs
  have : NeZero s.card := ⟨(FiniteCyclicSubgroups.card_pos s hs).ne'⟩
  apply Classical.choice
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator
    (α := FiniteCyclicSubgroups.carrierSubgroup s hs)
  exact right_certificate_of_equiv π hπ _
    (zmodMulEquivOfGenerator hg (FiniteCyclicSubgroups.card_carrierSubgroup s hs))

end RicciFlow.EtaSignature
