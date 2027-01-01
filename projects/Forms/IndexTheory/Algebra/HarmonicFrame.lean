import IndexTheory.Algebra.SU2Character
import IndexTheory.Algebra.QuaternionFrameAlgebra

/-!
# The quaternionic frame on harmonic polynomials

The linear vector fields `X_r = V_{e_r}`, `V_A P = Σ_i (A x)_i ∂_i P`, of left multiplication by
`i, j, k` act on real polynomials in four variables. They satisfy the quaternionic frame relations
`[X_s, X_{s+1}] = -2 X_{s+2}`, preserve harmonic homogeneous polynomials, have Casimir
`Σ_r X_r² = -j (j + 2)` on the harmonic polynomials `H_j` of degree `j`, and commute with every
substitution `P ↦ P(x · ū)`. With `IndexTheory.Algebra.QuaternionFrameAlgebra` this gives the
traces of `P ↦ P(x · ū)` on the eigenspaces of the frame form of the odd signature operator on
`H_j × H_j³` in every degree (`trace_ker_frameB_harmonic_any`, `trace_ker_frameB_harmonic`).
-/

noncomputable section


/-! ## The quaternionic frame on harmonic polynomials -/

namespace IndexTheory

namespace HarmonicFrame

open MvPolynomial SphericalCotangentDefect
open scoped Quaternion

local notation "Der4" => Derivation ℝ (MvPolynomial (Fin 4) ℝ) (MvPolynomial (Fin 4) ℝ)

/-- The quaternion units `i, j, k`. -/
def unitQ : Fin 3 → ℍ := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- The matrix of `y ↦ e_r y` in the coordinates `(re, imI, imJ, imK)`. -/
def frameMat (r : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ := leftMulMatrix (unitQ r)

/-- The linear vector field `x ↦ A x` acting on polynomials, `P ↦ Σ_i (A x)_i ∂_i P`. -/
def linVF (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Derivation ℝ (MvPolynomial (Fin 4) ℝ) (MvPolynomial (Fin 4) ℝ) :=
  ∑ i, (∑ m, A i m • (X m : MvPolynomial (Fin 4) ℝ)) • pderiv i

theorem linVF_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    linVF A P = ∑ i, (∑ m, A i m • (X m : MvPolynomial (Fin 4) ℝ)) * pderiv i P := by
  simp [linVF, Derivation.smul_apply, smul_eq_mul]

theorem linVF_X (A : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) :
    linVF A (X k) = ∑ m, A k m • (X m : MvPolynomial (Fin 4) ℝ) := by
  rw [linVF_apply]
  simp [pderiv_X, Pi.single_apply]

theorem linVF_smul (c : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) : linVF (c • A) = c • linVF A := by
  apply derivation_ext
  intro k
  rw [Derivation.smul_apply, linVF_X, linVF_X, Finset.smul_sum]
  simp [smul_smul]

/-- **Brackets of linear vector fields:** `[V_A, V_B] = V_{BA - AB}`. -/
theorem lie_linVF (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    ⁅linVF A, linVF B⁆ = linVF (B * A - A * B) := by
  apply derivation_ext
  intro i
  rw [Derivation.commutator_apply, linVF_X, linVF_X, linVF_X, map_sum, map_sum]
  simp only [Derivation.map_smul, linVF_X, Finset.smul_sum, smul_smul, Matrix.sub_apply,
    Matrix.mul_apply, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_comm

theorem frameMat_comm (s : Fin 3) :
    frameMat (s + 1) * frameMat s - frameMat s * frameMat (s + 1) =
      (-2 : ℝ) • frameMat (s + 2) := by
  ext i j
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [frameMat, unitQ, leftMulMatrix] <;> norm_num

theorem frameMat_sq (r : Fin 3) : frameMat r * frameMat r = -1 := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [frameMat, unitQ, leftMulMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- The frame relations for the polynomial vector fields `X_r = V_{e_r}`. -/
theorem linVF_frame_comm (s : Fin 3) (P : MvPolynomial (Fin 4) ℝ) :
    linVF (frameMat s) (linVF (frameMat (s + 1)) P) -
        linVF (frameMat (s + 1)) (linVF (frameMat s) P) =
      (-2 : ℝ) • linVF (frameMat (s + 2)) P := by
  have h := congrArg (fun D : Der4 =>
    D P) (lie_linVF (frameMat s) (frameMat (s + 1)))
  simp only [Derivation.commutator_apply] at h
  rw [h, frameMat_comm, linVF_smul, Derivation.smul_apply]

/-- Linear vector fields preserve homogeneity. -/
theorem linVF_isHomogeneous (A : Matrix (Fin 4) (Fin 4) ℝ) {P : MvPolynomial (Fin 4) ℝ}
    {j : ℕ} (hP : P.IsHomogeneous j) : (linVF A P).IsHomogeneous j := by
  rw [linVF_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have hl : (∑ m, A i m • (X m : MvPolynomial (Fin 4) ℝ)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun m _ => by
      rw [smul_eq_C_mul]
      exact (isHomogeneous_X ℝ m).C_mul _
  rcases j with _ | j
  · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
    rw [hP, pderiv_C, mul_zero]
    exact isHomogeneous_zero _ _ _
  · have h := hl.mul (hP.pderiv (i := i))
    rwa [show 1 + (j + 1 - 1) = j + 1 by omega] at h

/-- Partial derivatives commute. -/
theorem pderiv_comm (i k : Fin 4) (P : MvPolynomial (Fin 4) ℝ) :
    pderiv i (pderiv k P) = pderiv k (pderiv i P) := by
  have h : ⁅(pderiv i : Der4), (pderiv k : Der4)⁆ = 0 := by
    apply derivation_ext
    intro m
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  have h2 := congrArg (fun D : Der4 =>
    D P) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at h2
  exact sub_eq_zero.mp h2

theorem sum_smul_pderiv_apply (c : Fin 4 → ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    (∑ i, c i • (pderiv i : Der4)) P = ∑ i, c i • pderiv i P := by
  simp [Derivation.smul_apply]

/-- `[∂_k, V_A] = Σ_i A_{ik} ∂_i`. -/
theorem pderiv_linVF (A : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) (P : MvPolynomial (Fin 4) ℝ) :
    pderiv k (linVF A P) = linVF A (pderiv k P) + ∑ i, A i k • pderiv i P := by
  have h : ⁅(pderiv k : Der4), linVF A⁆ = ∑ i, A i k • (pderiv i : Der4) := by
    apply derivation_ext
    intro m
    rw [Derivation.commutator_apply, linVF_X, pderiv_X, sum_smul_pderiv_apply, map_sum]
    simp only [Derivation.map_smul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  have h2 := congrArg (fun D : Der4 => D P) h
  simp only [Derivation.commutator_apply, sum_smul_pderiv_apply] at h2
  rw [← h2]
  ring

/-- A skew-symmetric matrix pairs to zero with the (symmetric) Hessian. -/
theorem sum_skew_pderiv_pderiv (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.transpose = -A)
    (P : MvPolynomial (Fin 4) ℝ) :
    ∑ k, ∑ i, A i k • pderiv k (pderiv i P) = 0 := by
  have hs : ∑ k, ∑ i, A i k • pderiv k (pderiv i P) =
      -∑ k, ∑ i, A i k • pderiv k (pderiv i P) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hik : A k i = -A i k := by
      have := congrFun (congrFun hA i) k
      simpa [Matrix.transpose_apply] using this
    rw [hik, neg_smul, pderiv_comm]
  have h2 : (2 : ℝ) • ∑ k, ∑ i, A i k • pderiv k (pderiv i P) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hs]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Skew-symmetric linear vector fields commute with the Laplacian. -/
theorem laplacian_linVF (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.transpose = -A)
    (P : MvPolynomial (Fin 4) ℝ) :
    Fischer.laplacian (linVF A P) = linVF A (Fischer.laplacian P) := by
  rw [Fischer.laplacian_apply, Fischer.laplacian_apply, map_sum]
  have hk : ∀ k, pderiv k (pderiv k (linVF A P)) =
      linVF A (pderiv k (pderiv k P)) + 2 • ∑ i, A i k • pderiv k (pderiv i P) := by
    intro k
    rw [pderiv_linVF, map_add, pderiv_linVF, map_sum]
    simp only [Derivation.map_smul]
    have e : ∑ i, A i k • pderiv i (pderiv k P) = ∑ i, A i k • pderiv k (pderiv i P) :=
      Finset.sum_congr rfl fun i _ => by rw [pderiv_comm i k]
    rw [e, two_smul]
    abel
  rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib, ← Finset.smul_sum,
    sum_skew_pderiv_pderiv A hA, smul_zero, add_zero]

theorem frameMat_transpose (r : Fin 3) : (frameMat r).transpose = -frameMat r := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [frameMat, unitQ, leftMulMatrix]

/-- The frame vector fields preserve harmonic polynomials of each degree. -/
theorem linVF_mem_harmonic (r : Fin 3) {j : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : P ∈ Fischer.harmonic (σ := Fin 4) j) :
    linVF (frameMat r) P ∈ Fischer.harmonic (σ := Fin 4) j := by
  refine ⟨linVF_isHomogeneous _ hP.1, ?_⟩
  change Fischer.laplacian (linVF (frameMat r) P) = 0
  rw [laplacian_linVF _ (frameMat_transpose r), show Fischer.laplacian P = 0 from hP.2, map_zero]

/-- The frame identity `Σ_r (e_r x)_i (e_r x)_k = |x|² δ_{ik} - x_i x_k`. -/
theorem sum_frame_lin_mul (i k : Fin 4) :
    ∑ r : Fin 3, (∑ m, frameMat r i m • (X m : MvPolynomial (Fin 4) ℝ)) *
        (∑ m, frameMat r k m • (X m : MvPolynomial (Fin 4) ℝ)) =
      (if i = k then Fischer.quadric else 0) - X i * X k := by
  fin_cases i <;> fin_cases k <;>
    simp [frameMat, unitQ, leftMulMatrix, Fin.sum_univ_four, Fin.sum_univ_three, Fischer.quadric,
      smul_eq_C_mul] <;> ring

/-- `V_r(ℓ_{r,i}) = -X_i` since `e_r² = -1`. -/
theorem linVF_frame_lin (r : Fin 3) (i : Fin 4) :
    linVF (frameMat r) (∑ m, frameMat r i m • (X m : MvPolynomial (Fin 4) ℝ)) = -X i := by
  have h := frameMat_sq r
  rw [map_sum]
  simp only [Derivation.map_smul, linVF_X, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have : ∀ n, ∑ m, frameMat r i m * frameMat r m n = if i = n then -1 else 0 := by
    intro n
    have := congrFun (congrFun h i) n
    rw [Matrix.mul_apply] at this
    rw [this]
    simp only [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp
  simp only [← Finset.sum_smul, this, ite_smul, neg_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The Casimir of the frame.** `Σ_r X_r² P = q ΔP - 3 E P - Σ_{i,k} x_i x_k ∂_k ∂_i P`. -/
theorem sum_linVF_frame_sq (P : MvPolynomial (Fin 4) ℝ) :
    ∑ r : Fin 3, linVF (frameMat r) (linVF (frameMat r) P) =
      Fischer.quadric * Fischer.laplacian P - 3 • ∑ i, X i * pderiv i P -
        ∑ i, X i * ∑ k, X k * pderiv k (pderiv i P) := by
  have hr : ∀ r : Fin 3, linVF (frameMat r) (linVF (frameMat r) P) =
      -∑ i, X i * pderiv i P + ∑ i, ∑ k, ((∑ m, frameMat r i m • (X m : MvPolynomial (Fin 4) ℝ)) *
        (∑ m, frameMat r k m • (X m : MvPolynomial (Fin 4) ℝ))) * pderiv k (pderiv i P) := by
    intro r
    have hd : ∀ i, linVF (frameMat r) (pderiv i P) =
        ∑ k, (∑ m, frameMat r k m • (X m : MvPolynomial (Fin 4) ℝ)) * pderiv k (pderiv i P) :=
      fun i => linVF_apply _ _
    conv_lhs => rw [linVF_apply (frameMat r) P]
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, linVF_frame_lin, hd]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
  rw [Finset.sum_congr rfl fun r _ => hr r, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  have hsum : ∀ i : Fin 4, ∑ r : Fin 3, ∑ k, ((∑ m, frameMat r i m •
      (X m : MvPolynomial (Fin 4) ℝ)) * (∑ m, frameMat r k m • (X m : MvPolynomial (Fin 4) ℝ))) *
        pderiv k (pderiv i P) =
      ∑ k, ((if i = k then Fischer.quadric else 0) - X i * X k) * pderiv k (pderiv i P) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, sum_frame_lin_mul]
  rw [Finset.sum_congr rfl fun i _ => hsum i]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [Fischer.laplacian_apply, Finset.mul_sum]
  simp only [Finset.mul_sum, mul_assoc]
  abel

/-- **Casimir on harmonic polynomials:** `Σ_r X_r² = -j(j+2)` on `H_j`. -/
theorem sum_linVF_frame_sq_harmonic {j : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : P ∈ Fischer.harmonic (σ := Fin 4) j) :
    ∑ r : Fin 3, linVF (frameMat r) (linVF (frameMat r) P) =
      (-((j : ℝ) * (j + 2))) • P := by
  rw [sum_linVF_frame_sq, show Fischer.laplacian P = 0 from hP.2, mul_zero, zero_sub]
  have hE : ∑ i, X i * pderiv i P = (j : ℝ) • P := by
    rw [hP.1.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ]
  have hE2 : ∑ i, X i * ∑ k, X k * pderiv k (pderiv i P) = ((j : ℝ) * (j - 1)) • P := by
    rcases j with _ | j
    · have hP0 : P.IsHomogeneous 0 := hP.1
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP0
      have h0 : ∀ i, pderiv i P = 0 := fun i => by rw [hP0, pderiv_C]
      simp [h0]
    · have h1 : ∀ i, ∑ k, X k * pderiv k (pderiv i P) = (j : ℝ) • pderiv i P := by
        intro i
        have := (hP.1.pderiv (i := i)).sum_X_mul_pderiv
        rw [show j + 1 - 1 = j by omega, ← Nat.cast_smul_eq_nsmul ℝ] at this
        exact this
      simp only [h1, mul_smul_comm, ← Finset.smul_sum]
      rw [hP.1.sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      ring
  rw [hE, hE2]
  module

/-- The matrix of `x ↦ x * star u` commutes with the left multiplications. -/
theorem rightConj_comm_frameMat (u : ℍ) (r : Fin 3) :
    rightConjMulMatrix u * frameMat r = frameMat r * rightConjMulMatrix u := by
  ext i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;>
    simp [frameMat, unitQ, leftMulMatrix, rightConjMulMatrix, Matrix.mul_apply,
      Fin.sum_univ_four]

/-- Linear substitutions commuting with `A` commute with the vector field `V_A`. -/
theorem linSubst_linVF (M A : Matrix (Fin 4) (Fin 4) ℝ) (hMA : M * A = A * M)
    (P : MvPolynomial (Fin 4) ℝ) :
    Fischer.linSubst M (linVF A P) = linVF A (Fischer.linSubst M P) := by
  have hl : ∀ k, Fischer.linSubst M (∑ m, A k m • (X m : MvPolynomial (Fin 4) ℝ)) =
      ∑ i, M k i • ∑ m, A i m • (X m : MvPolynomial (Fin 4) ℝ) := by
    intro k
    simp only [map_sum, map_smul, Fischer.linSubst_X, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    congr 1
    have := congrFun (congrFun hMA k) n
    simp only [Matrix.mul_apply] at this
    exact this.symm
  rw [linVF_apply, linVF_apply, map_sum]
  simp only [map_mul, Fischer.pderiv_linSubst, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hl k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm]

end HarmonicFrame

end IndexTheory

/-! ## The frame form of `B` on harmonic polynomials, with `SU(2)` traces -/

namespace IndexTheory

namespace HarmonicFrame

open MvPolynomial SphericalCotangentDefect FrameAlgebra Quaternion
open scoped Quaternion

/-- The frame operator `X_r` on the harmonic polynomials of degree `j`. -/
def frameOp (j : ℕ) (r : Fin 3) : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j) :=
  (linVF (frameMat r)).toLinearMap.restrict fun _ hP => linVF_mem_harmonic r hP

theorem frameOp_apply (j : ℕ) (r : Fin 3) (P : Fischer.harmonic (σ := Fin 4) j) :
    (frameOp j r P : MvPolynomial (Fin 4) ℝ) = linVF (frameMat r) P := rfl

/-- The frame operators on `H_j` satisfy the quaternionic frame relations. -/
theorem isQuatFrame_frameOp (j : ℕ) : IsQuatFrame (frameOp j) := by
  intro s v
  apply Subtype.ext
  rw [Submodule.coe_sub, Submodule.coe_smul, frameOp_apply, frameOp_apply, frameOp_apply,
    frameOp_apply, frameOp_apply]
  exact linVF_frame_comm s v

/-- The Casimir of the frame on `H_j` is `-j(j+2)`. -/
theorem casimir_frameOp (j : ℕ) (v : Fischer.harmonic (σ := Fin 4) j) :
    frameOp j 0 (frameOp j 0 v) + frameOp j 1 (frameOp j 1 v) + frameOp j 2 (frameOp j 2 v) =
      (-((j : ℝ) * (j + 2))) • v := by
  apply Subtype.ext
  rw [Submodule.coe_add, Submodule.coe_add, Submodule.coe_smul]
  simp only [frameOp_apply]
  rw [← sum_linVF_frame_sq_harmonic v.2, Fin.sum_univ_three]

/-- The substitution `P ↦ P(x * star u)` commutes with the frame operators. -/
theorem substHarm_frameOp {u : ℍ} (hu : normSq u = 1) (j : ℕ) (s : Fin 3)
    (v : Fischer.harmonic (σ := Fin 4) j) :
    Fischer.substHarm (rightConjMulMatrix u) (SU2Character.rightConjMulMatrix_transpose_mul hu) j
        (frameOp j s v) =
      frameOp j s (Fischer.substHarm (rightConjMulMatrix u)
        (SU2Character.rightConjMulMatrix_transpose_mul hu) j v) := by
  apply Subtype.ext
  rw [Fischer.substHarm_apply, frameOp_apply, frameOp_apply, Fischer.substHarm_apply]
  exact linSubst_linVF _ _ (rightConj_comm_frameMat u s) v

end HarmonicFrame

end IndexTheory

/-! ## Traces on the eigenspaces of the frame form of `B` -/

namespace IndexTheory

namespace HarmonicFrame

open MvPolynomial SphericalCotangentDefect FrameAlgebra Quaternion
open scoped Quaternion

/-- **Spectrum of `B` on `H_j × H_j³` with `SU(2)` traces** (`j ≥ 1`). The trace of
`P ↦ P(x * star u)` on the `μ`-eigenspace of the frame operator `B` is `(j+3) U_j(Re u)` at
`μ = j + 2`, `(j-1) U_j(Re u)` at `μ = -j`, `(j+1) U_j(Re u)` at `μ = ±√(j(j+2))`, and `0`
otherwise. -/
theorem trace_ker_frameB_harmonic {u : ℍ} (hu : normSq u = 1) {j : ℕ} (hj : 1 ≤ j) (μ : ℝ) :
    LinearMap.trace ℝ _ ((liftW (Fischer.substHarm (rightConjMulMatrix u)
        (SU2Character.rightConjMulMatrix_transpose_mul hu) j)).restrict
      (mapsTo_ker_sub_smul (frameB (frameOp j)) _
        (liftW_frameB _ (substHarm_frameOp hu j)) μ)) =
      if μ = j + 2 then ((j : ℝ) + 3) * (Polynomial.Chebyshev.U ℝ j).eval u.re
      else if μ = -j then ((j : ℝ) - 1) * (Polynomial.Chebyshev.U ℝ j).eval u.re
      else if μ ^ 2 = j * (j + 2) then ((j : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ j).eval u.re
      else 0 := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
  rw [trace_ker_frameB (isQuatFrame_frameOp j) (j : ℝ) (casimir_frameOp j) _
    (substHarm_frameOp hu j) hj0 hj1 hj2 μ, SU2Character.trace_harm_rightConj hu j]
  split_ifs <;> field_simp

end HarmonicFrame

end IndexTheory

/-! ## The frame spectrum in degree zero and vanishing of the other eigenspaces -/

namespace IndexTheory

namespace HarmonicFrame

open MvPolynomial SphericalCotangentDefect FrameAlgebra Quaternion
open scoped Quaternion

section ZeroFrame

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

/-- With vanishing frame operators, `B(F, G) = (0, 2G)`, and the traces on its eigenspaces are
`tr L` at `μ = 0`, `3 tr L` at `μ = 2`, and `0` otherwise. -/
theorem trace_ker_frameB_of_zero (X : Fin 3 → Module.End ℝ H) (hX : ∀ r v, X r v = 0)
    (L : Module.End ℝ H) (hL : ∀ s v, L (X s v) = X s (L v)) (μ : ℝ) :
    LinearMap.trace ℝ _ ((liftW L).restrict
      (mapsTo_ker_sub_smul (frameB X) (liftW L) (liftW_frameB L hL) μ)) =
      if μ = 2 then 3 * LinearMap.trace ℝ H L else if μ = 0 then LinearMap.trace ℝ H L else 0 := by
  have hB : ∀ F G, frameB X (F, G) = (0, (2 : ℝ) • G) := by
    intro F G
    rw [frameB_apply]
    refine Prod.ext ?_ ?_
    · simp [div_apply, hX]
    · funext s
      simp [grad_apply, curl_apply, hX]
  have hmem : ∀ (w : H × (Fin 3 → H)),
      w ∈ LinearMap.ker (frameB X - μ • LinearMap.id) ↔ (-(μ • w.1) = 0 ∧ (2 - μ) • w.2 = 0) := by
    intro w
    obtain ⟨F, G⟩ := w
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hB,
      Prod.smul_mk, Prod.mk_sub_mk, Prod.mk_eq_zero, zero_sub, sub_smul]
  split_ifs with h2 h0
  · subst h2
    let e : (Fin 3 → H) ≃ₗ[ℝ] LinearMap.ker (frameB X - (2 : ℝ) • LinearMap.id) :=
      { toFun := fun G => ⟨(0, G), (hmem _).mpr ⟨by simp, by simp⟩⟩
        invFun := fun w => (w : H × (Fin 3 → H)).2
        left_inv := fun G => rfl
        right_inv := fun w => by
          apply Subtype.ext
          have h := ((hmem w).mp w.2).1
          have hF : (w : H × (Fin 3 → H)).1 = 0 := by
            rw [neg_eq_zero, smul_eq_zero] at h
            exact h.resolve_left two_ne_zero
          exact Prod.ext hF.symm rfl
        map_add' := fun G G' => by apply Subtype.ext; simp
        map_smul' := fun c G => by apply Subtype.ext; simp }
    rw [trace_eq_of_intertwine e (lift3 L) _ (fun G => by apply Subtype.ext; simp [e]),
      trace_lift3]
  · subst h0
    let e : H ≃ₗ[ℝ] LinearMap.ker (frameB X - (0 : ℝ) • LinearMap.id) :=
      { toFun := fun F => ⟨(F, 0), (hmem _).mpr ⟨by simp, by simp⟩⟩
        invFun := fun w => (w : H × (Fin 3 → H)).1
        left_inv := fun F => rfl
        right_inv := fun w => by
          apply Subtype.ext
          have h := ((hmem w).mp w.2).2
          have hG : (w : H × (Fin 3 → H)).2 = 0 := by
            rw [smul_eq_zero] at h
            exact h.resolve_left (by norm_num)
          exact Prod.ext rfl hG.symm
        map_add' := fun F F' => by apply Subtype.ext; simp
        map_smul' := fun c F => by apply Subtype.ext; simp }
    exact trace_eq_of_intertwine e L _ (fun F => by apply Subtype.ext; simp [e])
  · apply trace_restrict_of_eq_bot
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    obtain ⟨k1, k2⟩ := (hmem w).mp hw
    rw [neg_eq_zero, smul_eq_zero] at k1
    rw [smul_eq_zero] at k2
    exact Prod.ext (k1.resolve_left h0) (k2.resolve_left (sub_ne_zero.mpr (Ne.symm h2)))

end ZeroFrame

/-- In degree `0` the frame operators vanish. -/
theorem frameOp_zero_apply (r : Fin 3) (v : Fischer.harmonic (σ := Fin 4) 0) :
    frameOp 0 r v = 0 := by
  apply Subtype.ext
  rw [frameOp_apply, Submodule.coe_zero, linVF_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pderiv_eq_zero_of_hom_zero v.2.1 i, mul_zero]

/-- The traces on the frame eigenspaces in every degree `j`, for any operator `L` commuting with
the frame. -/
theorem trace_ker_frameB_harmonic_any (j : ℕ) (L : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j))
    (hL : ∀ s v, L (frameOp j s v) = frameOp j s (L v)) (μ : ℝ) :
    LinearMap.trace ℝ _ ((liftW L).restrict
      (mapsTo_ker_sub_smul (frameB (frameOp j)) (liftW L) (liftW_frameB L hL) μ)) =
      if j = 0 then
        (if μ = 2 then 3 * LinearMap.trace ℝ _ L else if μ = 0 then LinearMap.trace ℝ _ L else 0)
      else if μ = j + 2 then ((j : ℝ) + 3) / (j + 1) * LinearMap.trace ℝ _ L
      else if μ = -j then ((j : ℝ) - 1) / (j + 1) * LinearMap.trace ℝ _ L
      else if μ ^ 2 = j * (j + 2) then LinearMap.trace ℝ _ L else 0 := by
  by_cases hj : j = 0
  · subst hj
    rw [ite_eq_left rfl]
    exact trace_ker_frameB_of_zero (frameOp 0) frameOp_zero_apply L hL μ
  · rw [ite_eq_right hj]
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have hj2 : (j : ℝ) + 2 ≠ 0 := by positivity
    rw [trace_ker_frameB (isQuatFrame_frameOp j) (j : ℝ) (casimir_frameOp j) L hL hj0 hj1 hj2 μ]

end HarmonicFrame

end IndexTheory

end
