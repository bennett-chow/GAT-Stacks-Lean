import IndexTheory.Algebra.TwoSidedCharacter

/-!
# Rotations of `ℝ⁴` as two-sided quaternion multiplications

Every linear isometry `R` of `ℝ⁴ = ℍ` of determinant `1` is `x ↦ a x b̄` for unit quaternions
`a, b` (`exists_twoSided`). With `p = R(1)`, the map `x ↦ p̄ R(x)` fixes `1`, so it is
`rot3 A` for a `3 × 3` rotation `A` of the imaginary quaternions; `rot3 A` is multiplicative
(the cross product is preserved because `adj A = Aᵀ`), and an algebra automorphism of `ℍ` is inner:
`rot3 A y · T(x) = T(x) · y` for `T(x) = Σ_s rot3 A (e_s) x ē_s`, and some `T(e_t) ≠ 0`.

The oriented cotangent product of `x ↦ a x b̄` is `-(Re a + Re b)/(Re a - Re b)`
(`rotationCotProduct_twoMat`, with `x / 0 = 0`).
-/

noncomputable section

namespace IndexTheory

namespace TwoSidedChar

open SphericalCotangentDefect
open scoped Quaternion

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ### Rotations of the imaginary quaternions are inner automorphisms -/

/-- The map `x ↦ Re x + A (Im x)`. -/
def rot3 (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℍ) : ℍ :=
  ⟨x.re, A 0 0 * x.imI + A 0 1 * x.imJ + A 0 2 * x.imK,
    A 1 0 * x.imI + A 1 1 * x.imJ + A 1 2 * x.imK,
    A 2 0 * x.imI + A 2 1 * x.imJ + A 2 2 * x.imK⟩

theorem adjugate_eq_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose * A = 1)
    (hdet : A.det = 1) : A.adjugate = A.transpose := by
  have h1 : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
  calc A.adjugate = (A.transpose * A) * A.adjugate := by rw [hA, Matrix.one_mul]
    _ = A.transpose * (A * A.adjugate) := Matrix.mul_assoc _ _ _
    _ = A.transpose := by rw [h1, Matrix.mul_one]

/-- **Rotations preserve the quaternion product**: `rot3 A (x y) = rot3 A x · rot3 A y`. -/
theorem rot3_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose * A = 1) (hdet : A.det = 1)
    (x y : ℍ) : rot3 A (x * y) = rot3 A x * rot3 A y := by
  have hadj := adjugate_eq_transpose hA hdet
  have c : ∀ i j, A i j = A.adjugate j i := fun i j => by rw [hadj]; rfl
  have c00 := c 0 0
  have c01 := c 0 1
  have c02 := c 0 2
  have c10 := c 1 0
  have c11 := c 1 1
  have c12 := c 1 2
  have c20 := c 2 0
  have c21 := c 2 1
  have c22 := c 2 2
  simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const] at c00 c01 c02 c10 c11 c12 c20 c21 c22
  have o : ∀ i j, (A.transpose * A) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by
    rw [hA]
  have o00 := o 0 0
  have o01 := o 0 1
  have o02 := o 0 2
  have o10 := o 1 0
  have o11 := o 1 1
  have o12 := o 1 2
  have o20 := o 2 0
  have o21 := o 2 1
  have o22 := o 2 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 3) ≠ 1 by decide),
    Matrix.one_apply_ne (show (0 : Fin 3) ≠ 2 by decide),
    Matrix.one_apply_ne (show (1 : Fin 3) ≠ 0 by decide),
    Matrix.one_apply_ne (show (1 : Fin 3) ≠ 2 by decide),
    Matrix.one_apply_ne (show (2 : Fin 3) ≠ 0 by decide),
    Matrix.one_apply_ne (show (2 : Fin 3) ≠ 1 by decide)] at o00 o01 o02 o10 o11 o12 o20 o21 o22
  ext
  · simp only [rot3, Quaternion.re_mul]
    linear_combination x.imI * y.imI * o00 + x.imI * y.imJ * o01 + x.imI * y.imK * o02 +
      x.imJ * y.imI * o10 + x.imJ * y.imJ * o11 + x.imJ * y.imK * o12 +
      x.imK * y.imI * o20 + x.imK * y.imJ * o21 + x.imK * y.imK * o22
  · simp only [rot3, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    linear_combination (x.imJ * y.imK - x.imK * y.imJ) * c00 +
      (x.imK * y.imI - x.imI * y.imK) * c01 + (x.imI * y.imJ - x.imJ * y.imI) * c02
  · simp only [rot3, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    linear_combination (x.imJ * y.imK - x.imK * y.imJ) * c10 +
      (x.imK * y.imI - x.imI * y.imK) * c11 + (x.imI * y.imJ - x.imJ * y.imI) * c12
  · simp only [rot3, Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    linear_combination (x.imJ * y.imK - x.imK * y.imJ) * c20 +
      (x.imK * y.imI - x.imI * y.imK) * c21 + (x.imI * y.imJ - x.imJ * y.imI) * c22

/-- The quaternion basis `1, i, j, k`. -/
def qBasis : Fin 4 → ℍ := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- `T(x) = Σ_s rot3 A (e_s) x ē_s`. -/
def tMap (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℍ) : ℍ :=
  ∑ s, rot3 A (qBasis s) * x * star (qBasis s)

theorem sum_rot3_mul_basis (A : Matrix (Fin 3) (Fin 3) ℝ) (x y : ℍ) :
    ∑ s, rot3 A (y * qBasis s) * x * star (qBasis s) = tMap A x * y := by
  unfold tMap
  ext <;> simp [Fin.sum_univ_four, qBasis, rot3] <;> ring

theorem rot3_mul_tMap {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose * A = 1)
    (hdet : A.det = 1) (x y : ℍ) : rot3 A y * tMap A x = tMap A x * y := by
  rw [← sum_rot3_mul_basis A x y, tMap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rot3_mul hA hdet]
  simp only [mul_assoc]

theorem sum_star_tMap (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ t, star (qBasis t) * tMap A (qBasis t) = ((4 : ℝ) : ℍ) := by
  unfold tMap
  ext <;> simp [Fin.sum_univ_four, qBasis, rot3] <;> ring

/-- **Rotations of the imaginary quaternions are conjugations by unit quaternions.** -/
theorem exists_rot3_eq_conj {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.transpose * A = 1)
    (hdet : A.det = 1) :
    ∃ q : ℍ, Quaternion.normSq q = 1 ∧ ∀ y, rot3 A y = q * y * star q := by
  obtain ⟨t, ht⟩ : ∃ t, tMap A (qBasis t) ≠ 0 := by
    by_contra h
    push Not at h
    have h4 := sum_star_tMap A
    simp only [h, mul_zero, Finset.sum_const_zero] at h4
    have h5 := congrArg QuaternionAlgebra.re h4
    simp at h5
  set w := tMap A (qBasis t) with hw
  have hn : 0 < Quaternion.normSq w :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_eq_zero.not.mpr ht))
  set r := (Real.sqrt (Quaternion.normSq w))⁻¹ with hr
  refine ⟨r • w, ?_, fun y => ?_⟩
  · rw [Quaternion.normSq_smul, hr, inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
  · have hq1 : Quaternion.normSq (r • w) = 1 := by
      rw [Quaternion.normSq_smul, hr, inv_pow, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
    have hint : rot3 A y * (r • w) = (r • w) * y := by
      rw [mul_smul_comm, smul_mul_assoc, rot3_mul_tMap hA hdet]
    have hqq : (r • w) * star (r • w) = 1 := by
      rw [Quaternion.self_mul_star, hq1]
      simp
    calc rot3 A y = rot3 A y * ((r • w) * star (r • w)) := by rw [hqq, mul_one]
      _ = (r • w) * y * star (r • w) := by rw [← mul_assoc, hint]

/-! ### Rotations of `ℝ⁴` -/

theorem coord_linearMap (f : E4 →ₗ[ℝ] E4) (y : E4) (i : Fin 4) :
    f y i = ∑ k, standardMatrix f i k * y k := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr y]
  simp [map_sum, standardMatrix_apply, mul_comm]

theorem leftMulMatrix_coord (q z : ℍ) :
    (q * z) = ⟨∑ k, leftMulMatrix q 0 k * ![z.re, z.imI, z.imJ, z.imK] k,
      ∑ k, leftMulMatrix q 1 k * ![z.re, z.imI, z.imJ, z.imK] k,
      ∑ k, leftMulMatrix q 2 k * ![z.re, z.imI, z.imJ, z.imK] k,
      ∑ k, leftMulMatrix q 3 k * ![z.re, z.imI, z.imJ, z.imK] k⟩ := by
  ext <;> simp [leftMulMatrix, Fin.sum_univ_four] <;> ring

/-- The coordinates `(re, imI, imJ, imK)` of a quaternion. -/
def qCoord (x : ℍ) : Fin 4 → ℝ := ![x.re, x.imI, x.imJ, x.imK]

/-- **Every rotation of `ℝ⁴ = ℍ` is two-sided**: `R y = a y b̄` with `|a| = |b| = 1`. -/
theorem exists_twoSided (R : E4 ≃ₗᵢ[ℝ] E4)
    (hdet : LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) = 1) :
    ∃ a b : ℍ, Quaternion.normSq a = 1 ∧ Quaternion.normSq b = 1 ∧
      ∀ y, R y = Quaternion.linearIsometryEquivTuple
        (a * Quaternion.linearIsometryEquivTuple.symm y * star b) := by
  set M := standardMatrix (R.toLinearEquiv : E4 →ₗ[ℝ] E4) with hM
  have hcoord : ∀ y i, R y i = ∑ k, M i k * y k := fun y i =>
    coord_linearMap (R.toLinearEquiv : E4 →ₗ[ℝ] E4) y i
  have hMorth : M.transpose * M = 1 := by
    have hU := LinearIsometryEquiv.toMatrix_mem_unitaryGroup R
      (EuclideanSpace.basisFun (Fin 4) ℝ) (EuclideanSpace.basisFun (Fin 4) ℝ)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hU
    exact hU
  have hMdet : M.det = 1 := by rw [hM, det_standardMatrix, hdet]
  set p : ℍ := ⟨M 0 0, M 1 0, M 2 0, M 3 0⟩ with hp
  have hp1 : Quaternion.normSq p = 1 := by
    have h := congrFun (congrFun hMorth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq] at h
    rw [Quaternion.normSq_def']
    linear_combination h
  have hps : Quaternion.normSq (star p) = 1 := by rw [Quaternion.normSq_star, hp1]
  set G := leftMulMatrix (star p) * M with hGdef
  have hG : G.transpose * G = 1 := by
    rw [hGdef, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (leftMulMatrix (star p)).transpose,
      leftMulMatrix_transpose_mul hps, Matrix.one_mul, hMorth]
  have hGG : G * G.transpose = 1 := mul_eq_one_comm.mp hG
  have hGdet : G.det = 1 := by
    rw [hGdef, Matrix.det_mul, det_leftMulMatrix, hps, hMdet]
    norm_num
  have hpre : M 0 0 ^ 2 + M 1 0 ^ 2 + M 2 0 ^ 2 + M 3 0 ^ 2 = 1 := by
    rw [Quaternion.normSq_def'] at hp1
    exact hp1
  have hG00 : G 0 0 = 1 := by
    simp only [hGdef, Matrix.mul_apply, Fin.sum_univ_four, leftMulMatrix, hp]
    simp
    linear_combination hpre
  have hG10 : G 1 0 = 0 := by
    simp only [hGdef, Matrix.mul_apply, Fin.sum_univ_four, leftMulMatrix, hp]
    simp
    ring
  have hG20 : G 2 0 = 0 := by
    simp only [hGdef, Matrix.mul_apply, Fin.sum_univ_four, leftMulMatrix, hp]
    simp
    ring
  have hG30 : G 3 0 = 0 := by
    simp only [hGdef, Matrix.mul_apply, Fin.sum_univ_four, leftMulMatrix, hp]
    simp
    ring
  have hrow : G 0 1 = 0 ∧ G 0 2 = 0 ∧ G 0 3 = 0 := by
    have h := congrFun (congrFun hGG 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.one_apply_eq, hG00] at h
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [sq_nonneg (G 0 1), sq_nonneg (G 0 2), sq_nonneg (G 0 3)]
  obtain ⟨hG01, hG02, hG03⟩ := hrow
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j => G i.succ j.succ
  have hA : A.transpose * A = 1 := by
    ext i j
    have h := congrFun (congrFun hG i.succ) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    rw [Matrix.mul_apply]
    have hz : ∀ k : Fin 3, G 0 k.succ = 0 := by
      intro k
      fin_cases k
      · exact hG01
      · exact hG02
      · exact hG03
    simp only [Matrix.transpose_apply, hz, mul_zero, zero_add] at h
    change ∑ k : Fin 3, G k.succ i.succ * G k.succ j.succ = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [h]
    simp only [Matrix.one_apply, Fin.succ_inj]
  have hAdet : A.det = 1 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_four, hG10, hG20, hG30, hG00] at hGdet
    simp only [mul_zero, zero_mul, add_zero, Fin.val_zero, pow_zero, one_mul,
      Fin.succAbove_zero] at hGdet
    exact hGdet
  obtain ⟨q, hq1, hq⟩ := exists_rot3_eq_conj hA hAdet
  have hLHS : ∀ x : ℍ, star p * Quaternion.linearIsometryEquivTuple.symm
      (R (Quaternion.linearIsometryEquivTuple x)) =
      ⟨∑ j, G 0 j * qCoord x j, ∑ j, G 1 j * qCoord x j, ∑ j, G 2 j * qCoord x j,
        ∑ j, G 3 j * qCoord x j⟩ := by
    intro x
    ext <;>
      simp [hGdef, Fin.sum_univ_four, leftMulMatrix, hcoord, qCoord, hp,
        Matrix.vecMul, dotProduct] <;>
      ring
  have hfx : ∀ x : ℍ, star p * Quaternion.linearIsometryEquivTuple.symm
      (R (Quaternion.linearIsometryEquivTuple x)) = rot3 A x := by
    intro x
    rw [hLHS]
    ext <;> simp [Fin.sum_univ_four, qCoord, rot3, A, hG00, hG10, hG20, hG30, hG01, hG02, hG03]
  refine ⟨p * q, q, by rw [map_mul, hp1, hq1, one_mul], hq1, fun y => ?_⟩
  have h := hfx (Quaternion.linearIsometryEquivTuple.symm y)
  rw [LinearIsometryEquiv.apply_symm_apply, hq] at h
  have hpp : p * star p = 1 := by
    rw [Quaternion.self_mul_star, hp1]
    simp
  have h2 : Quaternion.linearIsometryEquivTuple.symm (R y) =
      p * q * Quaternion.linearIsometryEquivTuple.symm y * star q := by
    calc Quaternion.linearIsometryEquivTuple.symm (R y)
        = (p * star p) * Quaternion.linearIsometryEquivTuple.symm (R y) := by rw [hpp, one_mul]
      _ = p * (star p * Quaternion.linearIsometryEquivTuple.symm (R y)) := by rw [mul_assoc]
      _ = p * q * Quaternion.linearIsometryEquivTuple.symm y * star q := by
        rw [h, mul_assoc, mul_assoc, mul_assoc]
  rw [← h2, LinearIsometryEquiv.apply_symm_apply]

/-! ### The cotangent product of a two-sided rotation -/

theorem pfaffian_twoMat {a b : ℍ} (ha : Quaternion.normSq a = 1) (hb : Quaternion.normSq b = 1) :
    pfaffianFour (twoMat a b - (twoMat a b).transpose) = 4 * (b.re ^ 2 - a.re ^ 2) := by
  rw [Quaternion.normSq_def'] at ha hb
  simp only [pfaffianFour, twoMat, Matrix.sub_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Fin.sum_univ_four, leftMulMatrix, rightConjMulMatrix]
  simp
  linear_combination (-4 * (b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2 - 1)) * ha +
    (4 * (a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 - 1)) * hb

theorem det_one_sub_twoMat {a b : ℍ} (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) : (1 - twoMat a b).det = 4 * (a.re - b.re) ^ 2 := by
  rw [Quaternion.normSq_def'] at ha hb
  rw [det_fin_four]
  simp only [twoMat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, leftMulMatrix,
    rightConjMulMatrix]
  simp
  set NA := a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2
  set NB := b.re ^ 2 + b.imI ^ 2 + b.imJ ^ 2 + b.imK ^ 2
  linear_combination (NA * NB ^ 2 - 4 * a.re * b.re * NB + NB ^ 2 + 4 * b.re ^ 2 + 2 * NB - 4) * ha +
    (-4 * a.re * b.re - 4 * (NA - a.re ^ 2) + NB + 3) * hb

/-- **The cotangent product of `x ↦ a x b̄`** is `-(Re a + Re b)/(Re a - Re b)`. -/
theorem rotationCotProduct_twoMat {a b : ℍ} (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) :
    rotationCotProduct (twoMat a b) = -((a.re + b.re) / (a.re - b.re)) := by
  rw [rotationCotProduct, pfaffian_twoMat ha hb, det_one_sub_twoMat ha hb]
  by_cases h : a.re - b.re = 0
  · have h' : a.re = b.re := sub_eq_zero.mp h
    rw [h, h']
    simp
  · field_simp
    ring

end TwoSidedChar

end IndexTheory

end
