import IndexTheory.Algebra.SU2Character

/-!
# The `SU(2) × SU(2)` character on harmonic polynomials

For unit quaternions `a, b`, the trace of `P ↦ P(a x b̄)` on the real harmonic homogeneous
polynomials of degree `j` on `ℝ⁴ = ℍ` is `U_j(Re a) U_j(Re b)` (`trace_harm_twoMat`).

The substitution matrix `twoMat a b` is conjugate to `twoMat a' b'` with `a' = Re a + |Im a| i`,
`b' = Re b + |Im b| i`, which is diagonal in the complex coordinates `diagCoord` with eigenvalues
`p̄, q, p, q̄` (`p = a' b̄'`, `q = a' b'`). The trace on homogeneous polynomials is the coefficient of
a product of geometric series, `Σ_{k+l=j} U_k(Re p) U_l(Re q)`, and the Fischer splitting together
with the power series identity `(1 - t²) Σ_j U_j(x) U_j(y) t^j`-type relation gives the product
`U_j(Re a) U_j(Re b)` on harmonic polynomials.
-/

noncomputable section

namespace IndexTheory

namespace TwoSidedChar

open MvPolynomial SphericalCotangentDefect SU2Character
open scoped Quaternion

/-! ### The matrices of `x ↦ a x b̄` -/

theorem leftMulMatrix_mul (p q : ℍ) :
    leftMulMatrix (p * q) = leftMulMatrix p * leftMulMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMulMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem leftMulMatrix_one : leftMulMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftMulMatrix]

theorem leftMul_comm_rightConj (p q : ℍ) :
    leftMulMatrix p * rightConjMulMatrix q = rightConjMulMatrix q * leftMulMatrix p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMulMatrix, rightConjMulMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem leftMulMatrix_transpose_mul {u : ℍ} (hu : Quaternion.normSq u = 1) :
    (leftMulMatrix u).transpose * leftMulMatrix u = 1 := by
  rw [Quaternion.normSq_def'] at hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMulMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | linear_combination hu | ring

/-- The matrix of `x ↦ a x b̄` in the coordinates `(re, imI, imJ, imK)`. -/
def twoMat (a b : ℍ) : Matrix (Fin 4) (Fin 4) ℝ := leftMulMatrix a * rightConjMulMatrix b

theorem twoMat_mul (a b c d : ℍ) : twoMat a b * twoMat c d = twoMat (a * c) (b * d) := by
  unfold twoMat
  rw [leftMulMatrix_mul, rightConjMulMatrix_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (rightConjMulMatrix b), ← leftMul_comm_rightConj, Matrix.mul_assoc, Matrix.mul_assoc]

theorem twoMat_one : twoMat 1 1 = 1 := by
  rw [twoMat, leftMulMatrix_one, rightConjMulMatrix_one, Matrix.mul_one]

theorem twoMat_transpose_mul {a b : ℍ} (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) : (twoMat a b).transpose * twoMat a b = 1 := by
  unfold twoMat
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (leftMulMatrix a).transpose,
    leftMulMatrix_transpose_mul ha, Matrix.one_mul, rightConjMulMatrix_transpose_mul hb]

/-- `twoMat a b` is conjugate to its normal form `twoMat a' b'`. -/
theorem trace_polySubstHom_twoMat_normal (a b : ℍ) (j : ℕ) :
    LinearMap.trace ℝ _ (polySubstHom (twoMat a b) j) =
      LinearMap.trace ℝ _ (polySubstHom (twoMat ⟨a.re, imNorm a, 0, 0⟩
        ⟨b.re, imNorm b, 0, 0⟩) j) := by
  obtain ⟨v, hv, hva⟩ := exists_mul_eq_mul_normal a
  obtain ⟨w, hw, hwb⟩ := exists_mul_eq_mul_normal b
  have ha : a = v⁻¹ * (⟨a.re, imNorm a, 0, 0⟩ : ℍ) * v := by
    rw [mul_assoc, ← hva, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
  have hb : b = w⁻¹ * (⟨b.re, imNorm b, 0, 0⟩ : ℍ) * w := by
    rw [mul_assoc, ← hwb, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  have hM : twoMat a b = twoMat v⁻¹ w⁻¹ * twoMat ⟨a.re, imNorm a, 0, 0⟩
      ⟨b.re, imNorm b, 0, 0⟩ * twoMat v w := by
    rw [twoMat_mul, twoMat_mul, ← ha, ← hb]
  have hinv : twoMat v w * twoMat v⁻¹ w⁻¹ = 1 := by
    rw [twoMat_mul, mul_inv_cancel₀ hv, mul_inv_cancel₀ hw, twoMat_one]
  rw [hM, trace_polySubstHom_conj _ _ _ hinv]

/-- In the complex coordinates `diagCoord`, `x ↦ a' x b̄'` is diagonal. -/
theorem twoMat_map_normal (a1 a2 b1 b2 : ℝ) :
    (twoMat ⟨a1, a2, 0, 0⟩ ⟨b1, b2, 0, 0⟩).map (algebraMap ℝ ℂ) =
      diagCoordInv * Matrix.diagonal ![⟨a1 * b1 + a2 * b2, -(a2 * b1 - a1 * b2)⟩,
        ⟨a1 * b1 - a2 * b2, a1 * b2 + a2 * b1⟩, ⟨a1 * b1 + a2 * b2, a2 * b1 - a1 * b2⟩,
        ⟨a1 * b1 - a2 * b2, -(a1 * b2 + a2 * b1)⟩] * diagCoord := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [twoMat, diagCoord, diagCoordInv, leftMulMatrix, rightConjMulMatrix] <;>
    ring

/-! ### Chebyshev generating series -/

/-- The value `U_n(c)` of the Chebyshev polynomial of the second kind. -/
def chebVal (c : ℝ) (n : ℕ) : ℝ := (Polynomial.Chebyshev.U ℝ (n : ℤ)).eval c

theorem chebVal_zero (c : ℝ) : chebVal c 0 = 1 := by
  simp [chebVal, Polynomial.Chebyshev.U_zero]

theorem chebVal_one (c : ℝ) : chebVal c 1 = 2 * c := by
  simp [chebVal, Polynomial.Chebyshev.U_one]

theorem chebVal_add_two (c : ℝ) (n : ℕ) :
    chebVal c (n + 2) = 2 * c * chebVal c (n + 1) - chebVal c n := by
  have h := Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
  unfold chebVal
  push_cast
  rw [h]
  simp [Polynomial.eval_sub, Polynomial.eval_mul]

/-- The generating series `Σ_n U_n(c) tⁿ`. -/
def chebSeries (c : ℝ) : PowerSeries ℝ := PowerSeries.mk (chebVal c)

/-- The quadratic `1 - 2 c t + t²`. -/
def quadSeries (c : ℝ) : PowerSeries ℝ :=
  1 - PowerSeries.C (2 * c) * PowerSeries.X ^ 1 + PowerSeries.X ^ 2

theorem chebSeries_mul_quad (c : ℝ) : chebSeries c * quadSeries c = 1 := by
  have e : chebSeries c * quadSeries c = chebSeries c -
      PowerSeries.C (2 * c) * (chebSeries c * PowerSeries.X ^ 1) +
        chebSeries c * PowerSeries.X ^ 2 := by
    unfold quadSeries
    ring
  rw [e]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_one, chebSeries, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [chebVal_zero]
  | 1 => simp [chebVal_zero, chebVal_one]
  | n + 2 =>
    simp only [show 1 ≤ n + 2 by omega, show 2 ≤ n + 2 by omega, ite_true,
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
      show n + 2 ≠ 0 by omega, ite_false, chebVal_add_two]
    ring

/-- The series `Σ_n U_n(x) U_n(y) tⁿ`. -/
def prodSeries (x y : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => chebVal x n * chebVal y n

/-- The quartic `1 - 4xy t + (4x² + 4y² - 2) t² - 4xy t³ + t⁴`. -/
def quartSeries (x y : ℝ) : PowerSeries ℝ :=
  1 - (4 * x * y) • PowerSeries.X ^ 1 + (4 * x ^ 2 + 4 * y ^ 2 - 2) • PowerSeries.X ^ 2 -
    (4 * x * y) • PowerSeries.X ^ 3 + PowerSeries.X ^ 4

/-- **The Clebsch–Gordan series identity** `(Σ U_n(x) U_n(y) tⁿ) · quartic = 1 - t²`. -/
theorem prodSeries_mul_quart (x y : ℝ) :
    prodSeries x y * quartSeries x y = 1 - PowerSeries.X ^ 2 := by
  have e : prodSeries x y * quartSeries x y = prodSeries x y -
      (4 * x * y) • (prodSeries x y * PowerSeries.X ^ 1) +
      (4 * x ^ 2 + 4 * y ^ 2 - 2) • (prodSeries x y * PowerSeries.X ^ 2) -
      (4 * x * y) • (prodSeries x y * PowerSeries.X ^ 3) +
      prodSeries x y * PowerSeries.X ^ 4 := by
    unfold quartSeries
    simp only [mul_add, mul_sub, mul_one, mul_smul_comm]
  rw [e]
  ext n
  simp only [map_add, map_sub, map_smul, smul_eq_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_one, PowerSeries.coeff_X_pow, prodSeries, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [chebVal_zero]
  | 1 => simp [chebVal_zero, chebVal_one]; ring
  | 2 => simp [chebVal_zero, chebVal_one, chebVal_add_two]; ring
  | 3 => simp [chebVal_zero, chebVal_one, chebVal_add_two]; ring
  | n + 4 =>
    simp only [show 1 ≤ n + 4 by omega, show 2 ≤ n + 4 by omega, show 3 ≤ n + 4 by omega,
      show 4 ≤ n + 4 by omega, ite_true, show n + 4 - 1 = n + 3 by omega,
      show n + 4 - 2 = n + 2 by omega, show n + 4 - 3 = n + 1 by omega,
      show n + 4 - 4 = n by omega, show n + 4 ≠ 0 by omega, show n + 4 ≠ 2 by omega, ite_false,
      chebVal_add_two]
    ring

theorem quad_mul_quad {x y cp cq : ℝ} (h1 : cp + cq = 2 * x * y)
    (h2 : cp * cq = x ^ 2 + y ^ 2 - 1) :
    quadSeries cp * quadSeries cq = quartSeries x y := by
  unfold quadSeries quartSeries
  simp only [PowerSeries.smul_eq_C_mul]
  have e1 : (PowerSeries.C (4 * x * y) : PowerSeries ℝ) =
      PowerSeries.C (2 * cp) + PowerSeries.C (2 * cq) := by
    rw [← map_add]
    congr 1
    linarith
  have e2 : (PowerSeries.C (4 * x ^ 2 + 4 * y ^ 2 - 2) : PowerSeries ℝ) =
      PowerSeries.C 2 + PowerSeries.C (2 * cp) * PowerSeries.C (2 * cq) := by
    rw [← map_mul, ← map_add]
    congr 1
    linear_combination (-4) * h2
  rw [e1, e2, show (PowerSeries.C 2 : PowerSeries ℝ) = 2 from map_ofNat _ 2]
  ring

theorem one_sub_X_sq_mul_cheb {x y cp cq : ℝ} (h1 : cp + cq = 2 * x * y)
    (h2 : cp * cq = x ^ 2 + y ^ 2 - 1) :
    (1 - PowerSeries.X ^ 2) * (chebSeries cp * chebSeries cq) = prodSeries x y := by
  calc (1 - PowerSeries.X ^ 2) * (chebSeries cp * chebSeries cq)
      = (prodSeries x y * quartSeries x y) * (chebSeries cp * chebSeries cq) := by
        rw [prodSeries_mul_quart]
    _ = prodSeries x y * ((chebSeries cp * quadSeries cp) * (chebSeries cq * quadSeries cq)) := by
        rw [← quad_mul_quad h1 h2]
        ring
    _ = prodSeries x y := by
        rw [chebSeries_mul_quad, chebSeries_mul_quad, mul_one, mul_one]

/-- `U_j(x) U_j(y) = c_j - c_{j-2}` for the coefficients `c` of `Σ U_k(c_p) U_l(c_q)`. -/
theorem chebVal_mul_eq_coeff {x y cp cq : ℝ} (h1 : cp + cq = 2 * x * y)
    (h2 : cp * cq = x ^ 2 + y ^ 2 - 1) (j : ℕ) :
    chebVal x j * chebVal y j =
      PowerSeries.coeff j (chebSeries cp * chebSeries cq) -
        if 2 ≤ j then PowerSeries.coeff (j - 2) (chebSeries cp * chebSeries cq) else 0 := by
  have h := congrArg (PowerSeries.coeff j) (one_sub_X_sq_mul_cheb h1 h2)
  rw [sub_mul, one_mul, mul_comm (PowerSeries.X ^ 2), map_sub, PowerSeries.coeff_mul_X_pow']
    at h
  rw [h, prodSeries, PowerSeries.coeff_mk]

theorem coeff_geom_mul_geom (w z : ℂ) (n : ℕ) :
    PowerSeries.coeff n (geomSeries w * geomSeries z) = pairSum w z n := by
  rw [PowerSeries.coeff_mul]
  simp [geomSeries, pairSum]

/-- The trace of the normal form on homogeneous polynomials. -/
theorem trace_hom_twoMat_normal {a1 a2 b1 b2 : ℝ} (ha : a1 ^ 2 + a2 ^ 2 = 1)
    (hb : b1 ^ 2 + b2 ^ 2 = 1) (j : ℕ) :
    LinearMap.trace ℝ _ (polySubstHom (twoMat ⟨a1, a2, 0, 0⟩ ⟨b1, b2, 0, 0⟩) j) =
      PowerSeries.coeff j (chebSeries (a1 * b1 + a2 * b2) * chebSeries (a1 * b1 - a2 * b2)) := by
  apply Complex.ofReal_injective
  rw [trace_polySubstHom_ofReal, twoMat_map_normal,
    trace_polySubstHom_conj _ _ _ diagCoord_mul_diagCoordInv, trace_diagonal_eq_coeff,
    Fin.prod_univ_four]
  set P : ℂ := ⟨a1 * b1 + a2 * b2, a2 * b1 - a1 * b2⟩ with hP
  set P' : ℂ := ⟨a1 * b1 + a2 * b2, -(a2 * b1 - a1 * b2)⟩ with hP'
  set Q : ℂ := ⟨a1 * b1 - a2 * b2, a1 * b2 + a2 * b1⟩ with hQ
  set Q' : ℂ := ⟨a1 * b1 - a2 * b2, -(a1 * b2 + a2 * b1)⟩ with hQ'
  have hprod : (PowerSeries.mk fun k => (![P', Q, P, Q'] 0) ^ k) *
      (PowerSeries.mk fun k => (![P', Q, P, Q'] 1) ^ k) *
      (PowerSeries.mk fun k => (![P', Q, P, Q'] 2) ^ k) *
      (PowerSeries.mk fun k => (![P', Q, P, Q'] 3) ^ k) =
      (geomSeries P * geomSeries P') * (geomSeries Q * geomSeries Q') := by
    simp only [geomSeries, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hprod, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_geom_mul_geom, coeff_geom_mul_geom]
  have hPP : P * P' = 1 := by
    apply Complex.ext
    · simp only [hP, hP', Complex.mul_re, Complex.one_re]
      linear_combination (a1 ^ 2 + a2 ^ 2) * hb + ha
    · simp only [hP, hP', Complex.mul_im, Complex.one_im]
      ring
  have hQQ : Q * Q' = 1 := by
    apply Complex.ext
    · simp only [hQ, hQ', Complex.mul_re, Complex.one_re]
      linear_combination (a1 ^ 2 + a2 ^ 2) * hb + ha
    · simp only [hQ, hQ', Complex.mul_im, Complex.one_im]
      ring
  have sP : P + P' = Complex.ofRealHom (2 * (a1 * b1 + a2 * b2)) := by
    apply Complex.ext
    · simp [hP, hP']
      ring
    · simp [hP, hP']
  have sQ : Q + Q' = Complex.ofRealHom (2 * (a1 * b1 - a2 * b2)) := by
    apply Complex.ext
    · simp [hQ, hQ']
      ring
    · simp [hQ, hQ']
  rw [pairSum_eq_chebyshev P P' hPP _ Complex.ofRealHom sP,
    pairSum_eq_chebyshev Q Q' hQQ _ Complex.ofRealHom sQ]
  simp [chebSeries, chebVal]

theorem trace_hom_twoMat {a b : ℍ} (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) (j : ℕ) :
    LinearMap.trace ℝ _ (polySubstHom (twoMat a b) j) =
      PowerSeries.coeff j (chebSeries (a.re * b.re + imNorm a * imNorm b) *
        chebSeries (a.re * b.re - imNorm a * imNorm b)) := by
  rw [trace_polySubstHom_twoMat_normal]
  refine trace_hom_twoMat_normal ?_ ?_ j
  · rw [imNorm_sq]
    rw [Quaternion.normSq_def'] at ha
    linarith
  · rw [imNorm_sq]
    rw [Quaternion.normSq_def'] at hb
    linarith

/-- **The two-sided character.** For unit quaternions `a, b`, the trace of `P ↦ P(a x b̄)` on the
harmonic homogeneous polynomials of degree `j` is `U_j(Re a) U_j(Re b)`. -/
theorem trace_harm_twoMat {a b : ℍ} (ha : Quaternion.normSq a = 1)
    (hb : Quaternion.normSq b = 1) (j : ℕ) :
    LinearMap.trace ℝ _ (Fischer.substHarm (twoMat a b) (twoMat_transpose_mul ha hb) j) =
      chebVal a.re j * chebVal b.re j := by
  have ha2 : a.re ^ 2 + imNorm a ^ 2 = 1 := by
    rw [imNorm_sq]
    rw [Quaternion.normSq_def'] at ha
    linarith
  have hb2 : b.re ^ 2 + imNorm b ^ 2 = 1 := by
    rw [imNorm_sq]
    rw [Quaternion.normSq_def'] at hb
    linarith
  have h1 : (a.re * b.re + imNorm a * imNorm b) + (a.re * b.re - imNorm a * imNorm b) =
      2 * a.re * b.re := by ring
  have h2 : (a.re * b.re + imNorm a * imNorm b) * (a.re * b.re - imNorm a * imNorm b) =
      a.re ^ 2 + b.re ^ 2 - 1 := by
    linear_combination (b.re ^ 2 - 1) * ha2 - imNorm a ^ 2 * hb2
  rw [chebVal_mul_eq_coeff h1 h2 j]
  rcases Nat.lt_or_ge j 2 with hj | hj
  · rw [trace_substHarm_of_lt_two _ _ hj, trace_hom_twoMat ha hb, ite_eq_right (by omega),
      sub_zero]
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
    have hadd := Fischer.trace_substHom_add (twoMat a b) (twoMat_transpose_mul ha hb) n
    rw [substHom_eq_polySubstHom, substHom_eq_polySubstHom, trace_hom_twoMat ha hb,
      trace_hom_twoMat ha hb] at hadd
    rw [ite_eq_left hj, show n + 2 - 2 = n by omega]
    linarith

end TwoSidedChar

end IndexTheory

end
