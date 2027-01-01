/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.EtaSignature.NormalForm
import RicciFlow.EtaSignature.CyclicEvaluation
import RicciFlow.NumberTheory.ZMod.CircleRoots

/-! # Existence of oriented cyclic certificates for free real actions -/

namespace RicciFlow.EtaSignature

open IndexTheory.SphericalCotangentDefect IndexTheory.TwoSidedChar
open scoped Matrix

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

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

private theorem column_mem_sphere (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : Pᵀ * P = 1) (j : Fin 4) :
    WithLp.toLp 2 (fun i => P i j) ∈ S3 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖(WithLp.toLp 2 (fun i => P i j) : E4)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, pow_two] using
      congrArg (fun M => M j j) hP
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => P i j) : E4)]

private theorem fixed_column (R : E4 ≃ₗᵢ[ℝ] E4) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : Pᵀ * P = 1) (z w : Circle)
    (hmat : standardMatrix R.toLinearEquiv.toLinearMap = P * torusMatrix z w * Pᵀ)
    (j : Fin 4) (hcol : ∀ i, torusMatrix z w i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) :
    R (WithLp.toLp 2 (fun i => P i j)) = WithLp.toLp 2 (fun i => P i j) := by
  have hm : standardMatrix R.toLinearEquiv.toLinearMap * P = P * torusMatrix z w := by
    rw [hmat]
    simp only [Matrix.mul_assoc, hP, Matrix.mul_one]
  ext i
  change R.toLinearEquiv.toLinearMap (WithLp.toLp 2 (fun i => P i j)) i = P i j
  rw [coord_linearMap]
  simpa [Matrix.mul_apply, hcol, Matrix.one_apply] using congrArg (fun M => M i j) hm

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

private theorem weights_isUnit {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1)
    (H : Subgroup G) {d : ℕ} [NeZero d]
    (φ : Multiplicative (ZMod d) ≃* H) (a b : ZMod d)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : Pᵀ * P = 1)
    (hmat : standardMatrix (ρ (φ (Multiplicative.ofAdd 1))).toLinearEquiv.toLinearMap =
      P * torusMatrix (ZMod.toCircle a) (ZMod.toCircle b) * Pᵀ) :
    IsUnit a ∧ IsUnit b := by
  have hzero (k : ZMod d) (h : a * k = 0 ∨ b * k = 0) : k = 0 := by
    have hk : (φ (Multiplicative.ofAdd k) : G) = 1 := by
      rcases h with h | h
      · apply hfree _ ⟨_, column_mem_sphere P hP 0⟩
        apply fixed_column _ P hP _ _ (matrix_eq_weights ρ H φ a b P hP hmat _) 0
        intro i
        fin_cases i <;> simp [torusMatrix, h, Matrix.one_apply]
      · apply hfree _ ⟨_, column_mem_sphere P hP 2⟩
        apply fixed_column _ P hP _ _ (matrix_eq_weights ρ H φ a b P hP hmat _) 2
        intro i
        fin_cases i <;> simp [torusMatrix, h, Matrix.one_apply]
    have hφ : φ (Multiplicative.ofAdd k) = φ 1 := by
      apply Subtype.ext
      simpa using hk
    exact congrArg Multiplicative.toAdd (φ.injective hφ)
  constructor
  · apply IsLeftRegular.isUnit_of_finite
    intro x y hxy
    change a * x = a * y at hxy
    exact sub_eq_zero.mp (hzero (x - y) (Or.inl (by rw [mul_sub, hxy, sub_self])))
  · apply IsLeftRegular.isUnit_of_finite
    intro x y hxy
    change b * x = b * y at hxy
    exact sub_eq_zero.mp (hzero (x - y) (Or.inr (by rw [mul_sub, hxy, sub_self])))

private theorem exists_certificate_of_equiv {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1)
    (H : Subgroup G) {d : ℕ} [NeZero d] (φ : Multiplicative (ZMod d) ≃* H) :
    ∃ q : (ZMod d)ˣ, Nonempty (CyclicRestrictionCertificate ρ H d q) := by
  obtain ⟨z, w, P, hP, hp, hmat⟩ :=
    exists_pos_orthogonal_torus (ρ (φ (Multiplicative.ofAdd 1))) (hdet _)
  obtain ⟨hz, hw⟩ := circle_powers_eq_one ρ H φ z w P hP hmat
  obtain ⟨a, rfl⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one z hz
  obtain ⟨b, rfl⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one w hw
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := weights_isUnit ρ hfree H φ a b P hP hmat
  refine ⟨b * a⁻¹, ⟨{
    equiv := (LinearEquiv.smulOfUnit (M := ZMod d) a⁻¹).toAddEquiv
      |>.toMultiplicative.trans φ
    frame := P
    orthogonal := hP
    positive := hp
    generator_eq := ?_ }⟩⟩
  change standardMatrix (ρ (φ (Multiplicative.ofAdd
    ((a⁻¹ : (ZMod d)ˣ).val * 1)))).toLinearEquiv.toLinearMap = _
  rw [mul_one, matrix_eq_weights ρ H φ a.val b.val P hP hmat]
  change P * torusMatrix (ZMod.toCircle (a.val * (a⁻¹ : (ZMod d)ˣ).val))
    (ZMod.toCircle (b.val * (a⁻¹ : (ZMod d)ˣ).val)) * Pᵀ =
      P * standardMatrix (torusIsometry (ZMod.toCircle 1)
        (ZMod.toCircle ((b * a⁻¹).val * 1))).toLinearEquiv.toLinearMap * Pᵀ
  rw [standardMatrix_torusIsometry]
  simp only [Units.mul_inv, Units.val_mul, mul_one]

/-- Every finite cyclic restriction of a free determinant-one real action admits
an oriented certificate, with modulus the subgroup's actual cardinality. -/
theorem exists_cyclicRestrictionCertificate {G : Type*} [Group G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1)
    (H : Subgroup G) [Finite H] [IsCyclic H] :
    ∃ q : (ZMod (Nat.card H))ˣ,
      Nonempty (CyclicRestrictionCertificate ρ H (Nat.card H) q) :=
  exists_certificate_of_equiv ρ hdet hfree H (zmodCyclicMulEquiv inferInstance)

/-- A free finite real SO(4) action admits certificates on every canonical cyclic carrier.
The existential choice of residue weights is not an algorithm on arbitrary real entries. -/
theorem exists_cyclicCertificates {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (ρ : G →* (E4 ≃ₗᵢ[ℝ] E4))
    (hdet : ∀ g, LinearMap.det (ρ g).toLinearEquiv.toLinearMap = 1)
    (hfree : ∀ g : G, ∀ x : S3, ρ g (x : E4) = x → g = 1) :
    ∃ q : CyclicWeights G, Nonempty (CyclicCertificates ρ q) := by
  classical
  have h (s : Finset G) (hs : s ∈ FiniteCyclicSubgroups.cyclicCarriers G) :
      let : NeZero s.card := ⟨(FiniteCyclicSubgroups.card_pos s hs).ne'⟩
      ∃ q : (ZMod s.card)ˣ,
        Nonempty (CyclicRestrictionCertificate ρ
          (FiniteCyclicSubgroups.carrierSubgroup s hs) s.card q) := by
    let : NeZero s.card := ⟨(FiniteCyclicSubgroups.card_pos s hs).ne'⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator
      (α := FiniteCyclicSubgroups.carrierSubgroup s hs)
    exact exists_certificate_of_equiv ρ hdet hfree _
      (zmodMulEquivOfGenerator hg (FiniteCyclicSubgroups.card_carrierSubgroup s hs))
  let q : CyclicWeights G := fun s hs => (h s hs).choose
  exact ⟨q, ⟨fun s hs => Classical.choice (h s hs).choose_spec⟩⟩

end RicciFlow.EtaSignature
