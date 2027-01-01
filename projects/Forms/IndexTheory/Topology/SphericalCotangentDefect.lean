import Mathlib.Analysis.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import IndexTheory.Topology.OrientedOrthogonalSphereQuotient

/-!
# Cotangent defect sums of spherical space forms

For a finite group acting freely and orientation-preservingly on `ℝ⁴ = ℍ`, the finite sum
`-(1/|Γ|) Σ_{γ ≠ 1} cot(α_γ/2) cot(β_γ/2)`, with the rotation angles read off the actual
`4 × 4` matrices. With the right quaternion action it equals `(8n² + 1)/(12n)` for the binary
dihedral group of order `8n`, `361/180` for the binary icosahedral group, and
`(N - 1)(N - 2)/(3N)` for cyclic groups. The left action gives the negatives.

This is the finite right-hand side of the equivariant APS formula for the eta invariant of
`S³/Γ`. Its identification with the spectral eta invariant is not proved here.
-/

open Quaternion Matrix

namespace IndexTheory.SphericalCotangentDefect

/-- The Pfaffian of the upper triangle of a `4 × 4` real matrix. -/
def pfaffianFour (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

/-- Cofactor expansion of a `4 × 4` determinant. -/
theorem det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1)
          + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1))
      - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
          + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0))
      + A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0)
          + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0))
      - A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)
          + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three, submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def, pow_succ]
  ring

/-- The Pfaffian is multiplied by the determinant under congruence. -/
theorem pfaffianFour_congr (P A : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = -A) :
    pfaffianFour (P * A * Pᵀ) = P.det * pfaffianFour A := by
  have h : ∀ i j, A j i = -A i j := fun i j => by
    simpa using congrFun (congrFun hA i) j
  have h00 := h 0 0; have h11 := h 1 1; have h22 := h 2 2; have h33 := h 3 3
  have h10 := h 0 1; have h20 := h 0 2; have h30 := h 0 3
  have h21 := h 1 2; have h31 := h 1 3; have h32 := h 2 3
  rw [det_fin_four]
  simp only [pfaffianFour, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
  rw [h10, h20, h30, h21, h31, h32]
  have e0 : A 0 0 = 0 := by linarith
  have e1 : A 1 1 = 0 := by linarith
  have e2 : A 2 2 = 0 := by linarith
  have e3 : A 3 3 = 0 := by linarith
  rw [e0, e1, e2, e3]
  ring
/-- The oriented cotangent product of a `4 × 4` rotation matrix `R`, computed from `R` itself:
`Pf(R - Rᵀ) / det(1 - R)`.  For `R = P · blockRotation α β · Pᵀ` with `P ∈ SO(4)` it equals
`cot (α/2) * cot (β/2)` (see `rotationCotProduct_conj_blockRotation`). -/
noncomputable def rotationCotProduct (R : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  pfaffianFour (R - Rᵀ) / (1 - R).det

/-- Rotation by `α` in the oriented plane `(e₀, e₁)` and by `β` in the plane `(e₂, e₃)`. -/
noncomputable def blockRotation (α β : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos α, -Real.sin α, 0, 0; Real.sin α, Real.cos α, 0, 0;
     0, 0, Real.cos β, -Real.sin β; 0, 0, Real.sin β, Real.cos β]

private theorem pfaffianFour_blockRotation (α β : ℝ) :
    pfaffianFour (blockRotation α β - (blockRotation α β)ᵀ) = 4 * Real.sin α * Real.sin β := by
  simp [pfaffianFour, blockRotation]
  ring

private theorem det_one_sub_blockRotation (α β : ℝ) :
    (1 - blockRotation α β).det =
      (2 - 2 * Real.cos α) * (2 - 2 * Real.cos β) := by
  rw [det_fin_four]
  simp [blockRotation]
  linear_combination ((1 - Real.cos β) * (1 - Real.cos β) + Real.sin β * Real.sin β) *
      Real.sin_sq_add_cos_sq α + (2 - 2 * Real.cos α) * Real.sin_sq_add_cos_sq β

/-- The Pfaffian formula recovers the cotangent product of the two half angles. -/
theorem rotationCotProduct_blockRotation (α β : ℝ)
    (hα : Real.sin (α / 2) ≠ 0) (hβ : Real.sin (β / 2) ≠ 0) :
    rotationCotProduct (blockRotation α β) = Real.cot (α / 2) * Real.cot (β / 2) := by
  obtain ⟨a, rfl⟩ : ∃ a, α = 2 * a := ⟨α / 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, β = 2 * b := ⟨β / 2, by ring⟩
  have ha : 2 * a / 2 = a := by ring
  have hb : 2 * b / 2 = b := by ring
  rw [ha] at hα ⊢
  rw [hb] at hβ ⊢
  rw [rotationCotProduct, pfaffianFour_blockRotation, det_one_sub_blockRotation,
    Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_two_mul, Real.sin_two_mul,
    Real.cos_two_mul, Real.cos_two_mul]
  have hca : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := Real.cos_sq' a
  have hcb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := Real.cos_sq' b
  have hd : (2 - 2 * (2 * Real.cos a ^ 2 - 1)) * (2 - 2 * (2 * Real.cos b ^ 2 - 1)) =
      16 * Real.sin a ^ 2 * Real.sin b ^ 2 := by
    rw [hca, hcb]; ring
  rw [hd, div_mul_div_comm, div_eq_div_iff (by positivity) (mul_ne_zero hα hβ)]
  ring

/-- Congruence by a special orthogonal matrix does not change the cotangent product. -/
theorem rotationCotProduct_conj (P R : Matrix (Fin 4) (Fin 4) ℝ) (hP : Pᵀ * P = 1)
    (hdet : P.det = 1) :
    rotationCotProduct (P * R * Pᵀ) = rotationCotProduct R := by
  have hP' : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  have hpf : P * R * Pᵀ - (P * R * Pᵀ)ᵀ = P * (R - Rᵀ) * Pᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hanti : (R - Rᵀ)ᵀ = -(R - Rᵀ) := by simp
  have hone : 1 - P * R * Pᵀ = P * (1 - R) * Pᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hP']
  rw [rotationCotProduct, rotationCotProduct, hpf, pfaffianFour_congr _ _ hanti, hone,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
  ring

/-- **Coherent oriented angles.** If `R` is rotation by `α` and `β` in the two planes of a
positively oriented orthonormal frame (the columns of `P ∈ SO(4)`), then the intrinsic quantity
`rotationCotProduct R` equals `cot (α/2) cot (β/2)`. -/
theorem rotationCotProduct_conj_blockRotation (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : Pᵀ * P = 1)
    (hdet : P.det = 1) (α β : ℝ) (hα : Real.sin (α / 2) ≠ 0) (hβ : Real.sin (β / 2) ≠ 0) :
    rotationCotProduct (P * blockRotation α β * Pᵀ) = Real.cot (α / 2) * Real.cot (β / 2) := by
  rw [rotationCotProduct_conj P _ hP hdet, rotationCotProduct_blockRotation α β hα hβ]

/-- Matrix, in the coordinates `(re, imI, imJ, imK)`, of `x ↦ x * star q`. -/
def rightConjMulMatrix (q : ℍ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q.re, q.imI, q.imJ, q.imK; -q.imI, q.re, -q.imK, q.imJ;
     -q.imJ, q.imK, q.re, -q.imI; -q.imK, -q.imJ, q.imI, q.re]

/-- Matrix, in the coordinates `(re, imI, imJ, imK)`, of `x ↦ q * x`. -/
def leftMulMatrix (q : ℍ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q.re, -q.imI, -q.imJ, -q.imK; q.imI, q.re, -q.imK, q.imJ;
     q.imJ, q.imK, q.re, -q.imI; q.imK, -q.imJ, q.imI, q.re]

theorem det_rightConjMulMatrix (q : ℍ) : (rightConjMulMatrix q).det = normSq q ^ 2 := by
  rw [det_fin_four, normSq_def']
  simp [rightConjMulMatrix]
  ring

theorem det_leftMulMatrix (q : ℍ) : (leftMulMatrix q).det = normSq q ^ 2 := by
  rw [det_fin_four, normSq_def']
  simp [leftMulMatrix]
  ring

theorem one_sub_rightConjMulMatrix (q : ℍ) :
    1 - rightConjMulMatrix q = rightConjMulMatrix (1 - q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rightConjMulMatrix]

theorem one_sub_leftMulMatrix (q : ℍ) :
    1 - leftMulMatrix q = leftMulMatrix (1 - q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftMulMatrix]

theorem pfaffianFour_rightConjMulMatrix (q : ℍ) :
    pfaffianFour (rightConjMulMatrix q - (rightConjMulMatrix q)ᵀ) =
      -4 * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  simp [pfaffianFour, rightConjMulMatrix]
  ring

theorem pfaffianFour_leftMulMatrix (q : ℍ) :
    pfaffianFour (leftMulMatrix q - (leftMulMatrix q)ᵀ) =
      4 * (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) := by
  simp [pfaffianFour, leftMulMatrix]
  ring


local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The matrix of a linear endomorphism of `E4 = ℝ⁴` in the standard orthonormal basis (which
is positively oriented for the standard orientation of `ℝ⁴`). -/
noncomputable def standardMatrix (f : E4 →ₗ[ℝ] E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis f

theorem standardMatrix_apply (f : E4 →ₗ[ℝ] E4) (i j : Fin 4) :
    standardMatrix f i j = f (EuclideanSpace.single j 1) i := by
  simp [standardMatrix, LinearMap.toMatrix_apply]

theorem det_standardMatrix (f : E4 →ₗ[ℝ] E4) : (standardMatrix f).det = LinearMap.det f :=
  LinearMap.det_toMatrix _ f

/-- Right multiplication by `star u`, for a unit quaternion `u`, as a linear isometry of `ℍ`. -/
noncomputable def rightConjMulIsometry (u : unitary ℍ) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := x * star (u : ℍ)
  invFun x := x * (u : ℍ)
  map_add' x y := add_mul x y _
  map_smul' c x := smul_mul_assoc c x _
  left_inv x := by simp [mul_assoc, Unitary.star_mul_self_of_mem u.2]
  right_inv x := by simp [mul_assoc, Unitary.mul_star_self_of_mem u.2]
  norm_map' x := by simp [norm_mul, CStarRing.norm_of_mem_unitary u.2]

/-- Left multiplication by a unit quaternion as a linear isometry of `ℍ`. -/
noncomputable def leftMulIsometry (u : unitary ℍ) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun x := (u : ℍ) * x
  invFun x := star (u : ℍ) * x
  map_add' x y := mul_add _ x y
  map_smul' c x := mul_smul_comm c _ x
  left_inv x := by simp [← mul_assoc, Unitary.star_mul_self_of_mem u.2]
  right_inv x := by simp [← mul_assoc, Unitary.mul_star_self_of_mem u.2]
  norm_map' x := by simp [norm_mul, CStarRing.norm_of_mem_unitary u.2]

/-- The action `x ↦ x * u⁻¹` of the unit quaternions on `E4 = ℝ⁴ ≅ ℍ` (coordinates
`re, imI, imJ, imK`).  For the complex structure `x ↦ i * x` on `ℍ = ℂ ⊕ ℂ j` it is the
standard `SU(2)` action on `ℂ²`, and the standard orientation of `ℝ⁴` is the complex one. -/
noncomputable def quaternionRightAction : unitary ℍ →* (E4 ≃ₗᵢ[ℝ] E4) where
  toFun u := (Quaternion.linearIsometryEquivTuple.symm.trans (rightConjMulIsometry u)).trans
    Quaternion.linearIsometryEquivTuple
  map_one' := by
    ext x : 1
    change Quaternion.linearIsometryEquivTuple
      (Quaternion.linearIsometryEquivTuple.symm x * star ((1 : unitary ℍ) : ℍ)) = x
    rw [OneMemClass.coe_one, star_one, mul_one, LinearIsometryEquiv.apply_symm_apply]
  map_mul' u v := by
    ext x : 1
    change Quaternion.linearIsometryEquivTuple
        (Quaternion.linearIsometryEquivTuple.symm x * star ((u * v : unitary ℍ) : ℍ)) =
      Quaternion.linearIsometryEquivTuple (Quaternion.linearIsometryEquivTuple.symm
        (Quaternion.linearIsometryEquivTuple
          (Quaternion.linearIsometryEquivTuple.symm x * star (v : ℍ))) * star (u : ℍ))
    rw [LinearIsometryEquiv.symm_apply_apply, Submonoid.coe_mul, star_mul, mul_assoc]

/-- The action `x ↦ u * x` of the unit quaternions on `E4 = ℝ⁴ ≅ ℍ`; it differs from
`quaternionRightAction` by an orientation reversal (see the cotangent formulas below). -/
noncomputable def quaternionLeftAction : unitary ℍ →* (E4 ≃ₗᵢ[ℝ] E4) where
  toFun u := (Quaternion.linearIsometryEquivTuple.symm.trans (leftMulIsometry u)).trans
    Quaternion.linearIsometryEquivTuple
  map_one' := by
    ext x : 1
    change Quaternion.linearIsometryEquivTuple
      (((1 : unitary ℍ) : ℍ) * Quaternion.linearIsometryEquivTuple.symm x) = x
    rw [OneMemClass.coe_one, one_mul, LinearIsometryEquiv.apply_symm_apply]
  map_mul' u v := by
    ext x : 1
    change Quaternion.linearIsometryEquivTuple
        (((u * v : unitary ℍ) : ℍ) * Quaternion.linearIsometryEquivTuple.symm x) =
      Quaternion.linearIsometryEquivTuple ((u : ℍ) * Quaternion.linearIsometryEquivTuple.symm
        (Quaternion.linearIsometryEquivTuple
          ((v : ℍ) * Quaternion.linearIsometryEquivTuple.symm x)))
    rw [LinearIsometryEquiv.symm_apply_apply, Submonoid.coe_mul, mul_assoc]

theorem standardMatrix_quaternionRightAction (u : unitary ℍ) :
    standardMatrix (quaternionRightAction u).toLinearEquiv.toLinearMap =
      rightConjMulMatrix (u : ℍ) := by
  ext i j
  rw [standardMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [quaternionRightAction, rightConjMulIsometry, rightConjMulMatrix]

theorem standardMatrix_quaternionLeftAction (u : unitary ℍ) :
    standardMatrix (quaternionLeftAction u).toLinearEquiv.toLinearMap =
      leftMulMatrix (u : ℍ) := by
  ext i j
  rw [standardMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [quaternionLeftAction, leftMulIsometry, leftMulMatrix]


/-! ### Unit quaternions -/

theorem normSq_eq_one_of_mem_unitary {u : ℍ} (hu : u ∈ unitary ℍ) : normSq u = 1 := by
  have h := Unitary.star_mul_self_of_mem hu
  rw [Quaternion.star_mul_self] at h
  have := congrArg (fun q : ℍ => q.re) h
  simpa using this

theorem mem_unitary_of_normSq_eq_one {u : ℍ} (hu : normSq u = 1) : u ∈ unitary ℍ := by
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, hu]
  simp

theorem re_ne_one_of_normSq_eq_one {u : ℍ} (hu : normSq u = 1) (h1 : u ≠ 1) : u.re ≠ 1 := by
  intro hre
  apply h1
  rw [normSq_def', hre] at hu
  have hI : u.imI = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  have hJ : u.imJ = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  have hK : u.imK = 0 := by nlinarith [sq_nonneg u.imI, sq_nonneg u.imJ, sq_nonneg u.imK]
  ext <;> simp [hre, hI, hJ, hK]

private theorem normSq_one_sub {u : ℍ} (hu : normSq u = 1) : normSq (1 - u) = 2 * (1 - u.re) := by
  rw [normSq_def'] at hu ⊢
  simp
  linear_combination hu

/-- For a unit quaternion `u ≠ 1`, the action `x ↦ x * u⁻¹` has cotangent product
`-(1 + Re u)/(1 - Re u) = -cot² (θ/2)` where `Re u = cos θ`: its oriented angles are `θ, -θ`. -/
theorem rotationCotProduct_rightConjMulMatrix {u : ℍ} (hu : normSq u = 1) (h1 : u ≠ 1) :
    rotationCotProduct (rightConjMulMatrix u) = -((1 + u.re) / (1 - u.re)) := by
  have hre' : 1 - u.re ≠ 0 := sub_ne_zero.mpr (Ne.symm (re_ne_one_of_normSq_eq_one hu h1))
  have hn : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 - u.re ^ 2 := by
    rw [normSq_def'] at hu; linarith
  rw [rotationCotProduct, pfaffianFour_rightConjMulMatrix, one_sub_rightConjMulMatrix,
    det_rightConjMulMatrix, normSq_one_sub hu, hn]
  field_simp
  ring

/-- For a unit quaternion `u ≠ 1`, the action `x ↦ u * x` has cotangent product
`(1 + Re u)/(1 - Re u) = cot² (θ/2)`: its oriented angles are `θ, θ`. -/
theorem rotationCotProduct_leftMulMatrix {u : ℍ} (hu : normSq u = 1) (h1 : u ≠ 1) :
    rotationCotProduct (leftMulMatrix u) = (1 + u.re) / (1 - u.re) := by
  have hre' : 1 - u.re ≠ 0 := sub_ne_zero.mpr (Ne.symm (re_ne_one_of_normSq_eq_one hu h1))
  have hn : u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 - u.re ^ 2 := by
    rw [normSq_def'] at hu; linarith
  rw [rotationCotProduct, pfaffianFour_leftMulMatrix, one_sub_leftMulMatrix,
    det_leftMulMatrix, normSq_one_sub hu, hn]
  field_simp
  ring

theorem det_quaternionRightAction (u : unitary ℍ) :
    LinearMap.det (quaternionRightAction u).toLinearEquiv.toLinearMap = 1 := by
  rw [← det_standardMatrix, standardMatrix_quaternionRightAction, det_rightConjMulMatrix,
    normSq_eq_one_of_mem_unitary u.2, one_pow]

/-- The action `x ↦ x * u⁻¹` is free away from the origin. -/
theorem eq_one_of_quaternionRightAction_apply_eq (u : unitary ℍ) {x : E4} (hx : x ≠ 0)
    (h : quaternionRightAction u x = x) : u = 1 := by
  change Quaternion.linearIsometryEquivTuple
    (Quaternion.linearIsometryEquivTuple.symm x * star (u : ℍ)) = x at h
  have h' := congrArg Quaternion.linearIsometryEquivTuple.symm h
  rw [LinearIsometryEquiv.symm_apply_apply] at h'
  have hx' : Quaternion.linearIsometryEquivTuple.symm x ≠ 0 := by
    intro h0
    apply hx
    have := congrArg Quaternion.linearIsometryEquivTuple h0
    rwa [LinearIsometryEquiv.apply_symm_apply, map_zero] at this
  have hs : star (u : ℍ) = 1 := mul_left_cancel₀ hx' (h'.trans (mul_one _).symm)
  apply Subtype.ext
  rw [OneMemClass.coe_one, ← star_star (u : ℍ), hs, star_one]

/-! ### The cotangent defect -/

/-- **Cotangent defect** of a finite group `Γ` acting on `E4 = ℝ⁴` by linear isometries:
`-(1/|Γ|) ∑_{γ ≠ 1} cot(α_γ/2) cot(β_γ/2)`, where the cotangent product of each `ρ γ` is computed
from its actual matrix in the standard oriented basis (`rotationCotProduct`).  This is the finite
sum appearing on the right of the APS/Donnelly fixed-point formula
`η_APS(S³/ρΓ) = -(1/|Γ|) ∑_{γ≠1} cot(α_γ/2) cot(β_γ/2)` (APS sign convention, Lock–Viaclovsky's
sum is its negative).  The identification with the spectral eta invariant is *not* made here. -/
noncomputable def cotangentDefect {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4)) : ℝ :=
  -((Fintype.card Γ : ℝ)⁻¹ * ∑ γ ∈ Finset.univ.erase 1,
      rotationCotProduct (standardMatrix (ρ γ).toLinearEquiv.toLinearMap))

/-- The trivial group has zero cotangent defect. -/
theorem cotangentDefect_of_subsingleton {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [Subsingleton Γ] (ρ : Γ →* (E4 ≃ₗᵢ[ℝ] E4)) : cotangentDefect ρ = 0 := by
  have h : Finset.univ.erase (1 : Γ) = ∅ := by
    ext γ
    simp [Subsingleton.elim γ 1]
  rw [cotangentDefect, h, Finset.sum_empty, mul_zero, neg_zero]

private theorem ne_one_of_injective {Γ : Type*} [Group Γ] {φ : Γ →* unitary ℍ}
    (hφ : Function.Injective φ) {γ : Γ} (hγ : γ ≠ 1) : (φ γ : ℍ) ≠ 1 := by
  intro h
  apply hγ
  apply hφ
  rw [map_one]
  exact Subtype.ext (by simpa using h)

/-- Cotangent defect of `x ↦ x * φ(γ)⁻¹` for a faithful finite group of unit quaternions. -/
theorem cotangentDefect_quaternionRightAction {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (φ : Γ →* unitary ℍ) (hφ : Function.Injective φ) :
    cotangentDefect (quaternionRightAction.comp φ) =
      (Fintype.card Γ : ℝ)⁻¹ *
        ∑ γ ∈ Finset.univ.erase 1, (1 + (φ γ : ℍ).re) / (1 - (φ γ : ℍ).re) := by
  have h : ∀ γ ∈ Finset.univ.erase (1 : Γ),
      rotationCotProduct
          (standardMatrix ((quaternionRightAction.comp φ) γ).toLinearEquiv.toLinearMap) =
        -((1 + (φ γ : ℍ).re) / (1 - (φ γ : ℍ).re)) := by
    intro γ hγ
    rw [MonoidHom.comp_apply, standardMatrix_quaternionRightAction]
    exact rotationCotProduct_rightConjMulMatrix (normSq_eq_one_of_mem_unitary (φ γ).2)
      (ne_one_of_injective hφ (Finset.ne_of_mem_erase hγ))
  rw [cotangentDefect, Finset.sum_congr rfl h, Finset.sum_neg_distrib]
  ring

/-- Cotangent defect of `x ↦ φ(γ) * x` for a faithful finite group of unit quaternions. -/
theorem cotangentDefect_quaternionLeftAction {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (φ : Γ →* unitary ℍ) (hφ : Function.Injective φ) :
    cotangentDefect (quaternionLeftAction.comp φ) =
      -((Fintype.card Γ : ℝ)⁻¹ *
        ∑ γ ∈ Finset.univ.erase 1, (1 + (φ γ : ℍ).re) / (1 - (φ γ : ℍ).re)) := by
  have h : ∀ γ ∈ Finset.univ.erase (1 : Γ),
      rotationCotProduct
          (standardMatrix ((quaternionLeftAction.comp φ) γ).toLinearEquiv.toLinearMap) =
        (1 + (φ γ : ℍ).re) / (1 - (φ γ : ℍ).re) := by
    intro γ hγ
    rw [MonoidHom.comp_apply, standardMatrix_quaternionLeftAction]
    exact rotationCotProduct_leftMulMatrix (normSq_eq_one_of_mem_unitary (φ γ).2)
      (ne_one_of_injective hφ (Finset.ne_of_mem_erase hγ))
  rw [cotangentDefect, Finset.sum_congr rfl h]

/-- **Orientation reversal.** Left and right multiplication give opposite cotangent defects. -/
theorem cotangentDefect_quaternionLeftAction_eq_neg {Γ : Type*} [Group Γ] [Fintype Γ]
    [DecidableEq Γ] (φ : Γ →* unitary ℍ) (hφ : Function.Injective φ) :
    cotangentDefect (quaternionLeftAction.comp φ) =
      -cotangentDefect (quaternionRightAction.comp φ) := by
  rw [cotangentDefect_quaternionLeftAction φ hφ, cotangentDefect_quaternionRightAction φ hφ]


/-! ### Cotangent-square sums over roots of unity -/

section RootsOfUnity

open Finset Complex

private theorem one_sub_mul_sum_mul_pow (x : ℂ) (N : ℕ) :
    (1 - x) * ∑ j ∈ range N, (j : ℂ) * x ^ j =
      ∑ j ∈ range N, x ^ j - 1 - ((N : ℂ) - 1) * x ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    push_cast
    ring

private theorem geom_sum_root (x : ℂ) (N : ℕ) (hxN : x ^ N = 1) (hx : x ≠ 1) :
    ∑ j ∈ range N, x ^ j = 0 := by
  rw [geom_sum_eq hx, hxN, sub_self, zero_div]

/-- For an `N`-th root of unity `x ≠ 1`, `(1 + x)/(1 - x) = -1 - (2/N) ∑ j x^j`. -/
private theorem cayley_root (x : ℂ) (N : ℕ) (hN : N ≠ 0) (hxN : x ^ N = 1) (hx : x ≠ 1) :
    (1 + x) / (1 - x) = -1 - 2 / N * ∑ j ∈ range N, (j : ℂ) * x ^ j := by
  have h1 : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have key := one_sub_mul_sum_mul_pow x N
  rw [geom_sum_root x N hxN hx, hxN] at key
  have hS : ∑ j ∈ range N, (j : ℂ) * x ^ j = -N / (1 - x) := by
    rw [eq_div_iff h1, mul_comm, key]; ring
  rw [hS]
  field_simp
  ring

private theorem sum_pow_root {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (m : ℕ) :
    ∑ k ∈ range N, (ζ ^ m) ^ k = if N ∣ m then (N : ℂ) else 0 := by
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd m).mpr h]; simp
  · have hne : ζ ^ m ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd m).mp h')
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

private theorem sum_firstMoment {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) :
    ∑ k ∈ range N, ∑ j ∈ range N, (j : ℂ) * (ζ ^ k) ^ j = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [← Finset.mul_sum]
  have h : ∀ k, (ζ ^ k) ^ j = (ζ ^ j) ^ k := fun k => by rw [← pow_mul, ← pow_mul, mul_comm]
  simp_rw [h]
  rw [sum_pow_root hζ j]
  split_ifs with hd
  · have : j = 0 := Nat.eq_zero_of_dvd_of_lt hd (mem_range.mp hj)
    simp [this]
  · simp

private theorem inner_dvd_sum {N j : ℕ} (hj : j < N) :
    (j : ℂ) * ∑ l ∈ range N, (l : ℂ) * (if N ∣ j + l then (N : ℂ) else 0) =
      N * ((j : ℂ) * ((N : ℂ) - j)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · rw [Finset.sum_eq_single (N - j)]
    · have hd : N ∣ j + (N - j) := by rw [Nat.add_sub_cancel' hj.le]
      simp only [hd, ↓reduceIte]
      rw [Nat.cast_sub hj.le]
      ring
    · intro l hl hne
      have hlN := mem_range.mp hl
      have hnd : ¬ N ∣ j + l := by
        rintro ⟨c, hc⟩
        rcases c with _ | _ | c
        · omega
        · omega
        · nlinarith
      simp [hnd]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h

private theorem sum_id_range (N : ℕ) :
    ∑ j ∈ range N, (j : ℂ) = (N : ℂ) * ((N : ℂ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem sum_sq_range (N : ℕ) :
    ∑ j ∈ range N, (j : ℂ) ^ 2 = ((N : ℂ) - 1) * N * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem sum_mul_complement (N : ℕ) :
    ∑ j ∈ range N, (j : ℂ) * ((N : ℂ) - j) = ((N : ℂ) - 1) * N * (N + 1) / 6 := by
  have h : ∀ j : ℕ, (j : ℂ) * ((N : ℂ) - j) = N * j - (j : ℂ) ^ 2 := fun j => by ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_id_range, sum_sq_range]
  ring

private theorem sum_secondMoment {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) :
    ∑ k ∈ range N, (∑ j ∈ range N, (j : ℂ) * (ζ ^ k) ^ j) ^ 2 =
      N * (((N : ℂ) - 1) * N * (N + 1) / 6) := by
  have hexp : ∀ k, (∑ j ∈ range N, (j : ℂ) * (ζ ^ k) ^ j) ^ 2 =
      ∑ j ∈ range N, ∑ l ∈ range N, (j : ℂ) * (l * (ζ ^ (j + l)) ^ k) := by
    intro k
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k j,
      mul_comm k l]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [← sum_mul_complement, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [sum_pow_root hζ]
  exact inner_dvd_sum (mem_range.mp hj)

/-- **Cotangent-square sum over roots of unity.** For a primitive `N`-th root of unity `ζ`,
`∑_{k=1}^{N-1} ((1 + ζ^k)/(1 - ζ^k))² = -(N-1)(N-2)/3`.  Since
`(1 + e^{iθ})/(1 - e^{iθ}) = i cot (θ/2)`, this is `∑ cot² (π k / N) = (N-1)(N-2)/3`. -/
theorem sum_cayley_sq_primitiveRoot {ζ : ℂ} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) :
    ∑ k ∈ Ico 1 N, ((1 + ζ ^ k) / (1 - ζ ^ k)) ^ 2 = -(((N : ℂ) - 1) * ((N : ℂ) - 2) / 3) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set S : ℕ → ℂ := fun k => ∑ j ∈ range N, (j : ℂ) * (ζ ^ k) ^ j with hSdef
  have hterm : ∀ k ∈ Ico 1 N, ((1 + ζ ^ k) / (1 - ζ ^ k)) ^ 2 =
      1 + 4 / N * S k + 4 / N ^ 2 * S k ^ 2 := by
    intro k hk
    have hk' := mem_Ico.mp hk
    have hne : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hk'.2
    have hpow : (ζ ^ k) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [cayley_root _ N hN hpow hne]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ f : ℕ → ℂ, ∑ k ∈ Ico 1 N, f k = ∑ k ∈ range N, f k - f 0 := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hN)]
    ring
  rw [hsplit]
  have hS0 : S 0 = (N : ℂ) * ((N : ℂ) - 1) / 2 := by
    simp only [hSdef, pow_zero, one_pow, mul_one]
    exact sum_id_range N
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [show ∑ k ∈ range N, S k = 0 from sum_firstMoment hζ,
    show ∑ k ∈ range N, S k ^ 2 = N * (((N : ℂ) - 1) * N * (N + 1) / 6) from
      sum_secondMoment hζ, hS0]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- For a unit complex number `x ≠ 1`, the real number `(1 + Re x)/(1 - Re x)` is
`-((1 + x)/(1 - x))²`. -/
theorem cayley_sq_of_normSq_eq_one {x : ℂ} (hx : Complex.normSq x = 1) (hx1 : x ≠ 1) :
    (((1 + x.re) / (1 - x.re) : ℝ) : ℂ) = -((1 + x) / (1 - x)) ^ 2 := by
  have hn : x.re ^ 2 + x.im ^ 2 = 1 := by rw [Complex.normSq_apply] at hx; nlinarith
  have hre : x.re ≠ 1 := by
    intro h
    apply hx1
    have him : x.im = 0 := by nlinarith
    exact Complex.ext (by simp [h]) (by simp [him])
  have hre' : 1 - x.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hre)
  have h1 : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = x.im / (1 - x.re) := ⟨_, rfl⟩
  have hr' : r * (1 - x.re) = x.im := by rw [hr]; field_simp
  have hre2 : r * x.im = 1 + x.re := by
    have h0 : (1 - x.re) * (r * x.im - (1 + x.re)) = 0 := by linear_combination x.im * hr' + hn
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hre'
    · linarith
  have hw : (1 + x) / (1 - x) = Complex.I * (r : ℂ) := by
    rw [div_eq_iff h1]
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith
  rw [hw, mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
  have : r ^ 2 = (1 + x.re) / (1 - x.re) := by
    rw [eq_div_iff hre', ← hre2, ← hr']
    ring
  rw [this]
  ring

/-- **Classical cotangent-square sum.** For `N ≥ 1`,
`∑_{k=1}^{N-1} (1 + cos (2πk/N))/(1 - cos (2πk/N)) = (N-1)(N-2)/3`. -/
theorem sum_one_add_cos_div_one_sub_cos (N : ℕ) (hN : N ≠ 0) :
    ∑ k ∈ Ico 1 N, (1 + Real.cos (2 * Real.pi * k / N)) / (1 - Real.cos (2 * Real.pi * k / N)) =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) / 3 := by
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζdef
  have hpt : ∀ k ∈ Ico 1 N,
      (((1 + Real.cos (2 * Real.pi * k / N)) / (1 - Real.cos (2 * Real.pi * k / N)) : ℝ) : ℂ) =
        -((1 + ζ ^ k) / (1 - ζ ^ k)) ^ 2 := by
    intro k hk
    have hk' := mem_Ico.mp hk
    have hpow : ζ ^ k = Complex.exp (((2 * Real.pi * k / N : ℝ) : ℂ) * Complex.I) := by
      rw [hζdef, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hre : (ζ ^ k).re = Real.cos (2 * Real.pi * k / N) := by
      rw [hpow, Complex.exp_ofReal_mul_I_re]
    have hnorm : Complex.normSq (ζ ^ k) = 1 := by
      rw [hpow, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hne : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hk'.2
    rw [← hre]
    exact cayley_sq_of_normSq_eq_one hnorm hne
  have h := sum_cayley_sq_primitiveRoot hζ hN
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Finset.sum_congr rfl hpt, Finset.sum_neg_distrib, h]
  push_cast
  ring

end RootsOfUnity

/-! ### Binary dihedral groups as unit quaternions -/

/-- The quaternion unit `j`. -/
def quatJ : ℍ := ⟨0, 0, 1, 0⟩

private theorem normSq_coeComplex (z : ℂ) : normSq (z : ℍ) = Complex.normSq z := by
  rw [normSq_def', Complex.normSq_apply]
  simp
  ring

private theorem normSq_quatJ : normSq quatJ = 1 := by
  rw [normSq_def']
  simp [quatJ]

/-- `exp(2πik/N)` as a complex number. -/
private noncomputable abbrev rootOfUnity (N : ℕ) [NeZero N] (k : ZMod N) : ℂ :=
  ((ZMod.toCircle k : Circle) : ℂ)

/-- The standard quaternionic realization of `QuaternionGroup m` (binary dihedral group of
order `4m`): `a k ↦ e^{πik/m}` and `xa k ↦ j e^{πik/m}`, with `ℂ ⊂ ℍ` spanned by `1, i`. -/
noncomputable def binaryDihedralQuaternion (m : ℕ) [NeZero m] : QuaternionGroup m → ℍ
  | .a k => Quaternion.coeComplex (rootOfUnity (2 * m) k)
  | .xa k => quatJ * Quaternion.coeComplex (rootOfUnity (2 * m) k)

private theorem normSq_binaryDihedralQuaternion (m : ℕ) [NeZero m] (g : QuaternionGroup m) :
    normSq (binaryDihedralQuaternion m g) = 1 := by
  cases g with
  | a k => simp [binaryDihedralQuaternion, normSq_coeComplex]
  | xa k => simp [binaryDihedralQuaternion, normSq_coeComplex, normSq_quatJ]

private theorem rootOfUnity_add {N : ℕ} [NeZero N] (i j : ZMod N) :
    rootOfUnity N (i + j) = rootOfUnity N i * rootOfUnity N j := by
  rw [rootOfUnity, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem rootOfUnity_sub {N : ℕ} [NeZero N] (i j : ZMod N) :
    rootOfUnity N (j - i) = starRingEnd ℂ (rootOfUnity N i) * rootOfUnity N j := by
  rw [rootOfUnity, AddChar.map_sub_eq_div, div_eq_mul_inv, Circle.coe_mul,
    Circle.coe_inv_eq_conj, mul_comm]

private theorem rootOfUnity_half (m : ℕ) [NeZero m] :
    rootOfUnity (2 * m) ((m : ℕ) : ZMod (2 * m)) = -1 := by
  rw [rootOfUnity, ZMod.toCircle_natCast]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / ((2 * m : ℕ) : ℂ) =
      Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_pi_mul_I]

private theorem rootOfUnity_zero {N : ℕ} [NeZero N] : rootOfUnity N 0 = 1 := by
  simp [rootOfUnity]

private theorem rootOfUnity_re {N : ℕ} [NeZero N] (k : ZMod N) :
    (rootOfUnity N k).re = Real.cos (2 * Real.pi * k.val / N) := by
  rw [rootOfUnity, ZMod.toCircle_apply]
  have : 2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (N : ℂ) =
      ((2 * Real.pi * k.val / N : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- The binary dihedral group of order `4m`, as a group of unit quaternions. -/
noncomputable def binaryDihedralRep (m : ℕ) [NeZero m] : QuaternionGroup m →* unitary ℍ where
  toFun g := ⟨binaryDihedralQuaternion m g,
    mem_unitary_of_normSq_eq_one (normSq_binaryDihedralQuaternion m g)⟩
  map_one' := by
    apply Subtype.ext
    change binaryDihedralQuaternion m (QuaternionGroup.a 0) = 1
    simp [binaryDihedralQuaternion, rootOfUnity_zero]
  map_mul' g h := by
    apply Subtype.ext
    change binaryDihedralQuaternion m (g * h) =
      binaryDihedralQuaternion m g * binaryDihedralQuaternion m h
    cases g with
    | a i =>
      cases h with
      | a j =>
        simp only [QuaternionGroup.a_mul_a, binaryDihedralQuaternion]
        rw [rootOfUnity_add]
        ext <;> simp
      | xa j =>
        simp only [QuaternionGroup.a_mul_xa, binaryDihedralQuaternion]
        rw [rootOfUnity_sub]
        ext <;> simp [quatJ]
        ring
    | xa i =>
      cases h with
      | a j =>
        simp only [QuaternionGroup.xa_mul_a, binaryDihedralQuaternion]
        rw [rootOfUnity_add]
        ext <;> simp [quatJ] <;> ring
      | xa j =>
        simp only [QuaternionGroup.xa_mul_xa, binaryDihedralQuaternion]
        rw [add_sub_assoc, rootOfUnity_add, rootOfUnity_sub, rootOfUnity_half]
        ext <;> simp [quatJ] <;> ring

theorem binaryDihedralRep_a_re (m : ℕ) [NeZero m] (k : ZMod (2 * m)) :
    (binaryDihedralRep m (QuaternionGroup.a k) : ℍ).re =
      Real.cos (2 * Real.pi * k.val / ((2 * m : ℕ) : ℝ)) := by
  change (Quaternion.coeComplex (rootOfUnity (2 * m) k)).re = _
  rw [Quaternion.re_coeComplex, rootOfUnity_re]

theorem binaryDihedralRep_xa_re (m : ℕ) [NeZero m] (k : ZMod (2 * m)) :
    (binaryDihedralRep m (QuaternionGroup.xa k) : ℍ).re = 0 := by
  change (quatJ * Quaternion.coeComplex (rootOfUnity (2 * m) k)).re = 0
  simp [quatJ]

theorem binaryDihedralRep_injective (m : ℕ) [NeZero m] :
    Function.Injective (binaryDihedralRep m) := by
  have hcirc : ∀ {N : ℕ} [NeZero N] (i j : ZMod N),
      (rootOfUnity N i).re = (rootOfUnity N j).re →
      (rootOfUnity N i).im = (rootOfUnity N j).im → i = j := by
    intro N _ i j h1 h2
    apply ZMod.injective_toCircle
    exact Subtype.ext (Complex.ext h1 h2)
  have hnz : ∀ {N : ℕ} [NeZero N] (i : ZMod N),
      (rootOfUnity N i).re = 0 → (rootOfUnity N i).im = 0 → False := by
    intro N _ i h1 h2
    have h := Circle.normSq_coe (ZMod.toCircle i)
    rw [Complex.normSq_apply] at h
    change (rootOfUnity N i).re * (rootOfUnity N i).re +
      (rootOfUnity N i).im * (rootOfUnity N i).im = 1 at h
    rw [h1, h2] at h
    norm_num at h
  intro g h hgh
  have e := congrArg Subtype.val hgh
  change binaryDihedralQuaternion m g = binaryDihedralQuaternion m h at e
  have e0 := congrArg (fun q : ℍ => q.re) e
  have e1 := congrArg (fun q : ℍ => q.imI) e
  have e2 := congrArg (fun q : ℍ => q.imJ) e
  have e3 := congrArg (fun q : ℍ => q.imK) e
  cases g with
  | a i =>
    cases h with
    | a j =>
      simp [binaryDihedralQuaternion] at e0 e1
      rw [hcirc i j e0 e1]
    | xa j =>
      simp [binaryDihedralQuaternion, quatJ] at e2 e3
      exact (hnz j e2.symm (by linarith)).elim
  | xa i =>
    cases h with
    | a j =>
      simp [binaryDihedralQuaternion, quatJ] at e2 e3
      exact (hnz i e2 (by linarith)).elim
    | xa j =>
      simp [binaryDihedralQuaternion, quatJ] at e2 e3
      rw [hcirc i j e2 e3]

private def quaternionGroupEquiv (m : ℕ) : ZMod (2 * m) ⊕ ZMod (2 * m) ≃ QuaternionGroup m where
  toFun
    | .inl k => .a k
    | .inr k => .xa k
  invFun
    | .a k => .inl k
    | .xa k => .inr k
  left_inv := by rintro (k | k) <;> rfl
  right_inv := by rintro (k | k) <;> rfl

private theorem sum_quaternionGroup (m : ℕ) [NeZero m] (f : QuaternionGroup m → ℝ) :
    ∑ g, f g = ∑ k, f (.a k) + ∑ k, f (.xa k) := by
  rw [← Fintype.sum_equiv (quaternionGroupEquiv m) (fun s => f (quaternionGroupEquiv m s)) f
    (fun _ => rfl), Fintype.sum_sum_type]
  rfl

private theorem sum_zmod_val {N : ℕ} [NeZero N] (h : ℕ → ℝ) :
    ∑ k : ZMod N, h k.val = ∑ j ∈ Finset.range N, h j := by
  refine Finset.sum_nbij' (fun k => k.val) (fun j => (j : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro k _
    simp [ZMod.val_lt]
  · intro j _
    simp
  · intro k _
    simp
  · intro j hj
    simp [ZMod.val_cast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hj))]
  · intro k _
    rfl

/-- The finite sum `∑_{k=0}^{N-1} (1 + cos (2πk/N))/(1 - cos (2πk/N))`; the `k = 0` term is `0`
because `x / 0 = 0`. -/
private theorem sum_range_cayley (N : ℕ) (hN : N ≠ 0) :
    ∑ j ∈ Finset.range N, (1 + Real.cos (2 * Real.pi * j / N)) /
        (1 - Real.cos (2 * Real.pi * j / N)) = ((N : ℝ) - 1) * ((N : ℝ) - 2) / 3 := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hN),
    sum_one_add_cos_div_one_sub_cos N hN]
  simp

/-- **Binary dihedral cotangent defect.** For the binary dihedral group of order `4m` acting on
`ℝ⁴ = ℍ` by `x ↦ x g⁻¹` (the standard `SU(2)` action, complex orientation),
the cotangent defect is `(2m² + 1)/(6m)`. -/
theorem cotangentDefect_binaryDihedral (m : ℕ) [NeZero m] :
    cotangentDefect (quaternionRightAction.comp (binaryDihedralRep m)) =
      (2 * (m : ℝ) ^ 2 + 1) / (6 * m) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [cotangentDefect_quaternionRightAction _ (binaryDihedralRep_injective m),
    QuaternionGroup.card, Finset.sum_erase _ (by simp), sum_quaternionGroup]
  simp only [binaryDihedralRep_a_re, binaryDihedralRep_xa_re]
  rw [sum_zmod_val (fun j => (1 + Real.cos (2 * Real.pi * j / ((2 * m : ℕ) : ℝ))) /
      (1 - Real.cos (2 * Real.pi * j / ((2 * m : ℕ) : ℝ)))),
    sum_range_cayley (2 * m) (by simp [NeZero.ne m])]
  simp only [add_zero, sub_zero, div_one, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **The blueprint's `D*₈ₙ` value.** The binary dihedral group of order `8n`
(`QuaternionGroup (2n)`) has cotangent defect `(8n² + 1)/(12n)`. -/
theorem cotangentDefect_binaryDihedral_order_eight_mul (n : ℕ) [NeZero n] :
    cotangentDefect (quaternionRightAction.comp (binaryDihedralRep (2 * n))) =
      (8 * (n : ℝ) ^ 2 + 1) / (12 * n) := by
  rw [cotangentDefect_binaryDihedral]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  push_cast
  field_simp
  ring


/-! ### Explicit rotation angles, complex structure, and the quotient hypotheses -/

/-- Right multiplication by `e^{-iθ}` is literally rotation by `-θ` in the plane `(1, i)` and by
`θ` in the plane `(j, k)`. -/
theorem rightConjMulMatrix_cos_sin (θ : ℝ) :
    rightConjMulMatrix ⟨Real.cos θ, Real.sin θ, 0, 0⟩ = blockRotation (-θ) θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rightConjMulMatrix, blockRotation]

/-- Left multiplication by `e^{iθ}` is rotation by `θ` in both planes `(1, i)` and `(j, k)`. -/
theorem leftMulMatrix_cos_sin (θ : ℝ) :
    leftMulMatrix ⟨Real.cos θ, Real.sin θ, 0, 0⟩ = blockRotation θ θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftMulMatrix, blockRotation]

/-- Right multiplications commute with the complex structure `x ↦ i * x`; for this complex
structure `(1, i·1, j, i·j) = (1, i, j, k)` is the standard basis, so the complex orientation of
`ℂ² = ℍ` is the standard orientation of `ℝ⁴`. -/
theorem leftMulMatrix_I_mul_rightConjMulMatrix (q : ℍ) :
    leftMulMatrix ⟨0, 1, 0, 0⟩ * rightConjMulMatrix q =
      rightConjMulMatrix q * leftMulMatrix ⟨0, 1, 0, 0⟩ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftMulMatrix, rightConjMulMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- The determinant hypothesis of the oriented sphere-quotient construction. -/
theorem det_quaternionRightAction_comp {Γ : Type*} [Group Γ] (φ : Γ →* unitary ℍ) (a : Γ) :
    LinearMap.det ((quaternionRightAction.comp φ) a).toLinearEquiv.toLinearMap = 1 :=
  det_quaternionRightAction (φ a)

/-- The freeness hypothesis of the oriented sphere-quotient construction. -/
theorem quaternionRightAction_comp_free {Γ : Type*} [Group Γ] (φ : Γ →* unitary ℍ)
    (hφ : Function.Injective φ) (a : Γ) (x : Metric.sphere (0 : E4) 1)
    (h : (quaternionRightAction.comp φ) a (x : E4) = x) : a = 1 := by
  have hx : (x : E4) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have h1 := eq_one_of_quaternionRightAction_apply_eq (φ a) hx h
  apply hφ
  rw [h1, map_one]

/-! ### Cyclic calibration -/

/-- The cyclic group of order `N`, acting through `k ↦ e^{2πik/N} ∈ ℂ ⊂ ℍ`. -/
noncomputable def cyclicRep (N : ℕ) [NeZero N] : Multiplicative (ZMod N) →* unitary ℍ where
  toFun k := ⟨Quaternion.coeComplex (rootOfUnity N k.toAdd),
    mem_unitary_of_normSq_eq_one (by simp [normSq_coeComplex])⟩
  map_one' := by
    apply Subtype.ext
    simp [rootOfUnity_zero]
  map_mul' x y := by
    apply Subtype.ext
    change Quaternion.coeComplex (rootOfUnity N (x.toAdd + y.toAdd)) =
      Quaternion.coeComplex (rootOfUnity N x.toAdd) * Quaternion.coeComplex (rootOfUnity N y.toAdd)
    rw [rootOfUnity_add, Quaternion.coeComplex_mul]

theorem cyclicRep_re (N : ℕ) [NeZero N] (k : Multiplicative (ZMod N)) :
    (cyclicRep N k : ℍ).re = Real.cos (2 * Real.pi * k.toAdd.val / N) := by
  change (Quaternion.coeComplex (rootOfUnity N k.toAdd)).re = _
  rw [Quaternion.re_coeComplex, rootOfUnity_re]

theorem cyclicRep_injective (N : ℕ) [NeZero N] : Function.Injective (cyclicRep N) := by
  intro x y h
  have e := congrArg Subtype.val h
  change Quaternion.coeComplex (rootOfUnity N x.toAdd) =
    Quaternion.coeComplex (rootOfUnity N y.toAdd) at e
  have e0 := congrArg (fun q : ℍ => q.re) e
  have e1 := congrArg (fun q : ℍ => q.imI) e
  simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex] at e0 e1
  have : x.toAdd = y.toAdd :=
    ZMod.injective_toCircle (Subtype.ext (Complex.ext e0 e1))
  exact Multiplicative.toAdd.injective this

/-- **Cyclic calibration.** The cyclic group of order `N` acting on `ℂ² = ℍ` by
`diag(e^{2πik/N}, e^{-2πik/N})` (that is, `x ↦ x * e^{-2πik/N}`) has cotangent defect
`(N - 1)(N - 2)/(3N)`. -/
theorem cotangentDefect_cyclic (N : ℕ) [NeZero N] :
    cotangentDefect (quaternionRightAction.comp (cyclicRep N)) =
      ((N : ℝ) - 1) * ((N : ℝ) - 2) / (3 * N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [cotangentDefect_quaternionRightAction _ (cyclicRep_injective N), Finset.sum_erase _ (by simp),
    Fintype.card_multiplicative, ZMod.card]
  simp only [cyclicRep_re]
  rw [Fintype.sum_equiv Multiplicative.toAdd _
      (fun k : ZMod N => (1 + Real.cos (2 * Real.pi * k.val / N)) /
        (1 - Real.cos (2 * Real.pi * k.val / N))) (fun _ => rfl),
    sum_zmod_val (fun j => (1 + Real.cos (2 * Real.pi * j / N)) /
      (1 - Real.cos (2 * Real.pi * j / N))), sum_range_cayley N (NeZero.ne N)]
  field_simp

/-- The order-two central action `x ↦ -x` has zero cotangent defect. -/
theorem cotangentDefect_cyclic_two :
    cotangentDefect (quaternionRightAction.comp (cyclicRep 2)) = 0 := by
  rw [cotangentDefect_cyclic]
  norm_num

/-- The trivial action has zero cotangent defect. -/
theorem cotangentDefect_cyclic_one :
    cotangentDefect (quaternionRightAction.comp (cyclicRep 1)) = 0 := by
  rw [cotangentDefect_cyclic]
  norm_num

/-! ### The binary icosahedral group -/

/-- The 120 elements of the binary icosahedral group, scaled by `4`, with coordinates in
`ℤ[√5]` (`⟨a, b⟩ = a + b√5`), sorted by real part. -/
def icosianData : Fin 120 → ℍ[ℤ√5] := ![
  ⟨⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨-1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨-1, -1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨-1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨-1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨-2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, -1⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, -1⟩, ⟨-2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, -1⟩, ⟨2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩⟩,
  ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩⟩,
  ⟨⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨2, 0⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 1⟩, ⟨2, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨-1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, -1⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨1, 1⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩,
  ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨-2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩, ⟨2, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨1, -1⟩, ⟨-2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩,
  ⟨⟨1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩,
  ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩]
/-- Left multiplication table of the first generator. -/
private def icosianTabA : Fin 120 → Fin 120 :=
  ![13, 33, 51, 37, 2, 35, 9, 48, 22, 62, 18, 7, 25, 87, 58, 45, 14, 50, 75, 46, 3, 54, 79, 1,
    17, 77, 21, 5, 19, 59, 29, 15, 0, 96, 36, 92, 63, 99, 43, 53, 8, 39, 12, 72, 10, 88, 91, 38,
    108, 55, 95, 115, 49, 78, 93, 67, 34, 6, 103, 89, 30, 16, 113, 85, 52, 26, 41, 70, 4, 24, 64,
    11, 81, 28, 31, 109, 47, 107, 80, 111, 66, 76, 20, 56, 27, 83, 23, 119, 104, 90, 60, 100,
    114, 98, 42, 102, 118, 40, 65, 116, 73, 44, 69, 105, 74, 61, 32, 94, 112, 101, 57, 97, 71,
    110, 84, 117, 82, 68, 86, 106]
/-- Left multiplication table of the second generator. -/
private def icosianTabB : Fin 120 → Fin 120 :=
  ![9, 14, 18, 22, 0, 2, 8, 13, 21, 33, 1, 3, 7, 51, 63, 17, 26, 36, 50, 25, 30, 58, 62, 6, 10,
    35, 38, 12, 29, 37, 43, 5, 11, 75, 16, 45, 49, 48, 55, 15, 20, 19, 28, 54, 4, 78, 53, 60, 77,
    80, 88, 92, 47, 52, 79, 85, 24, 32, 96, 46, 73, 23, 87, 95, 34, 40, 67, 72, 27, 31, 39, 42,
    59, 66, 41, 115, 65, 91, 100, 99, 104, 64, 71, 70, 74, 103, 44, 108, 114, 76, 82, 90, 107,
    81, 84, 109, 113, 57, 61, 89, 94, 69, 83, 93, 102, 56, 68, 112, 116, 118, 86, 98, 106, 111,
    117, 119, 97, 101, 105, 110]
/-- Breadth-first parent of each element. -/
private def icosianParent : Fin 120 → Fin 120 :=
  ![32, 23, 4, 11, 68, 27, 57, 11, 6, 0, 44, 32, 27, 0, 1, 31, 61, 24, 2, 28, 82, 8, 3, 86, 69,
    12, 65, 68, 42, 28, 20, 69, 106, 9, 56, 5, 34, 3, 47, 70, 97, 74, 71, 30, 86, 35, 19, 76, 7,
    52, 18, 13, 64, 39, 21, 38, 105, 110, 21, 29, 90, 98, 9, 14, 81, 98, 80, 66, 106, 101, 83,
    112, 67, 100, 84, 33, 89, 48, 45, 22, 78, 93, 116, 85, 114, 63, 110, 13, 50, 99, 91, 77, 51,
    54, 107, 50, 33, 116, 111, 37, 91, 117, 95, 58, 88, 118, 119, 92, 87, 75, 119, 113, 108, 62,
    92, 51, 108, 115, 96, 0]
/-- Generator used to reach each element from its parent. -/
private def icosianParentGen : Fin 120 → Fin 2 :=
  ![0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1,
    1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1,
    0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1,
    0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0]
/-- Breadth-first depth of each element. -/
private def icosianDepth : Fin 120 → ℕ :=
  ![3, 4, 4, 4, 3, 4, 3, 4, 4, 4, 4, 3, 4, 4, 5, 11, 10, 11, 5, 11, 9, 5, 5, 3, 10, 5, 10, 3, 10,
    11, 10, 10, 2, 5, 10, 5, 11, 5, 10, 10, 9, 10, 9, 11, 3, 6, 12, 9, 5, 11, 6, 5, 10, 11, 6,
    11, 9, 2, 6, 12, 9, 9, 5, 6, 9, 9, 9, 10, 2, 9, 9, 8, 11, 9, 9, 6, 8, 6, 7, 6, 8, 8, 8, 8, 8,
    7, 2, 5, 7, 7, 8, 7, 6, 7, 8, 7, 6, 8, 8, 6, 8, 8, 8, 7, 8, 8, 1, 7, 6, 7, 1, 7, 7, 6, 7, 6,
    7, 7, 7, 0]
/-- Index of the inverse (conjugate) element. -/
private def icosianInv : Fin 120 → Fin 120 :=
  ![0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20,
    19, 18, 17, 16, 15, 14, 13, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 74, 73, 72, 71,
    70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48,
    47, 46, 45, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 106, 105, 104, 103, 102, 101,
    100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 118, 117, 116, 115, 114, 113, 112,
    111, 110, 109, 108, 107, 119]

/-- Indices of the generators `(1 + i + j + k)/2` and `(φ + φ⁻¹ i + j)/2` in `icosianData`. -/
private def icosianGen : Fin 2 → Fin 120 := ![106, 110]

/-- Left multiplication tables of the two generators. -/
private def icosianTab : Fin 2 → Fin 120 → Fin 120 := ![icosianTabA, icosianTabB]

private def qbeq (p q : ℍ[ℤ√5]) : Bool :=
  decide (p.re = q.re) && decide (p.imI = q.imI) && decide (p.imJ = q.imJ) &&
    decide (p.imK = q.imK)

private theorem eq_of_qbeq {p q : ℍ[ℤ√5]} (h : qbeq p q = true) : p = q := by
  simp only [qbeq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact QuaternionAlgebra.ext h1 h2 h3 h4

private theorem icosianTab_check : ∀ c : Fin 2, ∀ i : Fin 120,
    qbeq (icosianData (icosianGen c) * icosianData i)
      ((⟨4, 0⟩ : ℤ√5) • icosianData (icosianTab c i)) = true := by
  decide +kernel

private theorem icosianInv_check : ∀ i : Fin 120,
    qbeq (star (icosianData i)) (icosianData (icosianInv i)) = true := by
  decide +kernel

private theorem icosianParent_check : ∀ i : Fin 120, i = 119 ∨
    (icosianTab (icosianParentGen i) (icosianParent i) = i ∧
      icosianDepth (icosianParent i) < icosianDepth i) := by
  decide +kernel

private theorem icosianData_injective_check : ∀ i j : Fin 120,
    qbeq (icosianData i) (icosianData j) = true → i = j := by
  decide +kernel

private theorem icosianRe_check : List.ofFn (fun i => (icosianData i).re) =
    List.replicate 1 ⟨-4, 0⟩ ++ List.replicate 12 ⟨-1, -1⟩ ++ List.replicate 20 ⟨-2, 0⟩ ++
      List.replicate 12 ⟨1, -1⟩ ++ List.replicate 30 ⟨0, 0⟩ ++ List.replicate 12 ⟨-1, 1⟩ ++
      List.replicate 20 ⟨2, 0⟩ ++ List.replicate 12 ⟨1, 1⟩ ++ List.replicate 1 ⟨4, 0⟩ := by
  decide +kernel

private theorem icosianData_one : icosianData 119 = ⟨⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ :=
  eq_of_qbeq (by decide +kernel)

private theorem icosianData_genOne : icosianData 106 = ⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩ :=
  eq_of_qbeq (by decide +kernel)

private theorem icosianData_genTwo : icosianData 110 = ⟨⟨1, 1⟩, ⟨-1, 1⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩ :=
  eq_of_qbeq (by decide +kernel)

/-- The embedding `ℤ[√5] → ℝ`. -/
noncomputable def sqrtFiveToReal : ℤ√5 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 5, by rw [Real.mul_self_sqrt (by norm_num)]; norm_num⟩

private theorem sqrtFiveToReal_apply (a : ℤ√5) :
    sqrtFiveToReal a = a.re + a.im * Real.sqrt 5 := by
  simp [sqrtFiveToReal]

private theorem sqrtFiveToReal_injective : Function.Injective sqrtFiveToReal := by
  refine Zsqrtd.lift_injective _ fun n h => ?_
  have h1 : n ≤ 2 := by nlinarith
  have h2 : -2 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- Coordinatewise image of a quaternion over `ℤ[√5]` in `ℍ`. -/
noncomputable def icosianToReal (q : ℍ[ℤ√5]) : ℍ :=
  ⟨sqrtFiveToReal q.re, sqrtFiveToReal q.imI, sqrtFiveToReal q.imJ, sqrtFiveToReal q.imK⟩

private theorem icosianToReal_mul (p q : ℍ[ℤ√5]) :
    icosianToReal (p * q) = icosianToReal p * icosianToReal q := by
  ext <;> simp [icosianToReal] <;> ring

private theorem icosianToReal_smul (r : ℤ√5) (q : ℍ[ℤ√5]) :
    icosianToReal (r • q) = sqrtFiveToReal r • icosianToReal q := by
  ext <;> simp [icosianToReal]

private theorem icosianToReal_star (q : ℍ[ℤ√5]) :
    icosianToReal (star q) = star (icosianToReal q) := by
  ext <;> simp [icosianToReal]

private theorem icosianToReal_injective : Function.Injective icosianToReal := by
  intro p q h
  exact QuaternionAlgebra.ext (sqrtFiveToReal_injective (congrArg (fun x : ℍ => x.re) h))
    (sqrtFiveToReal_injective (congrArg (fun x : ℍ => x.imI) h))
    (sqrtFiveToReal_injective (congrArg (fun x : ℍ => x.imJ) h))
    (sqrtFiveToReal_injective (congrArg (fun x : ℍ => x.imK) h))

/-- The `i`-th of the 120 elements of the binary icosahedral group, as a real quaternion. -/
noncomputable def icosianElt (i : Fin 120) : ℍ := (4 : ℝ)⁻¹ • icosianToReal (icosianData i)

private theorem icosianElt_mul_tab (c : Fin 2) (i : Fin 120) :
    icosianElt (icosianGen c) * icosianElt i = icosianElt (icosianTab c i) := by
  have h := congrArg icosianToReal (eq_of_qbeq (icosianTab_check c i))
  rw [icosianToReal_mul, icosianToReal_smul] at h
  have h4 : sqrtFiveToReal ⟨4, 0⟩ = 4 := by simp [sqrtFiveToReal_apply]
  rw [h4] at h
  rw [icosianElt, icosianElt, icosianElt, smul_mul_smul_comm, h, smul_smul]
  congr 1
  norm_num

private theorem icosianElt_one : icosianElt 119 = 1 := by
  rw [icosianElt, icosianData_one]
  ext <;> simp [icosianToReal, sqrtFiveToReal_apply]

private theorem star_icosianElt (i : Fin 120) : star (icosianElt i) = icosianElt (icosianInv i) := by
  rw [icosianElt, icosianElt, ← eq_of_qbeq (icosianInv_check i), icosianToReal_star,
    Quaternion.star_smul]

private theorem icosianElt_injective : Function.Injective icosianElt := by
  intro i j h
  apply icosianData_injective_check i j
  have h' : icosianToReal (icosianData i) = icosianToReal (icosianData j) := by
    have := congrArg (fun x : ℍ => (4 : ℝ) • x) h
    simpa [icosianElt, smul_smul] using this
  rw [icosianToReal_injective h']
  simp [qbeq]

/-- `(1 + i + j + k)/2`. -/
noncomputable def icosianGenOne : ℍ := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- `(φ + φ⁻¹ i + j)/2`, where `φ = (1 + √5)/2` and `φ⁻¹ = (√5 - 1)/2`. -/
noncomputable def icosianGenTwo : ℍ := ⟨(1 + Real.sqrt 5) / 4, (Real.sqrt 5 - 1) / 4, 1 / 2, 0⟩

private theorem sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem normSq_icosianGenOne : normSq icosianGenOne = 1 := by
  rw [normSq_def']
  simp [icosianGenOne]
  norm_num

theorem normSq_icosianGenTwo : normSq icosianGenTwo = 1 := by
  rw [normSq_def']
  simp [icosianGenTwo]
  linear_combination (1 / 8 : ℝ) * sqrt_five_sq

private theorem icosianGenOne_eq : icosianGenOne = icosianElt 106 := by
  rw [icosianElt, icosianData_genOne]
  ext <;> simp [icosianGenOne, icosianToReal, sqrtFiveToReal_apply] <;> norm_num

private theorem icosianGenTwo_eq : icosianGenTwo = icosianElt 110 := by
  rw [icosianElt, icosianData_genTwo]
  ext <;> simp [icosianGenTwo, icosianToReal, sqrtFiveToReal_apply] <;> ring

/-- The two generators as unit quaternions. -/
noncomputable def icosianGenUnit : Fin 2 → unitary ℍ :=
  ![⟨icosianGenOne, mem_unitary_of_normSq_eq_one normSq_icosianGenOne⟩,
    ⟨icosianGenTwo, mem_unitary_of_normSq_eq_one normSq_icosianGenTwo⟩]

private theorem icosianGenUnit_coe (c : Fin 2) :
    (icosianGenUnit c : ℍ) = icosianElt (icosianGen c) := by
  fin_cases c
  · exact icosianGenOne_eq
  · exact icosianGenTwo_eq

/-- **The binary icosahedral group** `2I ⊂ Sp(1)`: the subgroup of unit quaternions generated by
`(1 + i + j + k)/2` and `(φ + φ⁻¹ i + j)/2`, `φ = (1 + √5)/2`. -/
noncomputable def binaryIcosahedralGroup : Subgroup (unitary ℍ) :=
  Subgroup.closure (Set.range icosianGenUnit)

private theorem icosianElt_parent (i : Fin 120) (hi : i ≠ 119) :
    icosianElt i =
        icosianElt (icosianGen (icosianParentGen i)) * icosianElt (icosianParent i) ∧
      icosianDepth (icosianParent i) < icosianDepth i := by
  rcases icosianParent_check i with h | ⟨h1, h2⟩
  · exact absurd h hi
  · exact ⟨by rw [icosianElt_mul_tab, h1], h2⟩

private theorem icosianElt_mul_aux (d : ℕ) :
    ∀ i j : Fin 120, icosianDepth i = d → ∃ k, icosianElt i * icosianElt j = icosianElt k := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i j hd
    by_cases hi : i = 119
    · exact ⟨j, by rw [hi, icosianElt_one, one_mul]⟩
    · obtain ⟨hpar, hlt⟩ := icosianElt_parent i hi
      obtain ⟨k, hk⟩ := ih _ (hd ▸ hlt) (icosianParent i) j rfl
      exact ⟨icosianTab (icosianParentGen i) k, by rw [hpar, mul_assoc, hk, icosianElt_mul_tab]⟩

private theorem icosianElt_mem_aux (d : ℕ) :
    ∀ i : Fin 120, icosianDepth i = d →
      ∃ x ∈ binaryIcosahedralGroup, (x : ℍ) = icosianElt i := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hd
    by_cases hi : i = 119
    · exact ⟨1, Subgroup.one_mem _, by rw [hi, icosianElt_one]; rfl⟩
    · obtain ⟨hpar, hlt⟩ := icosianElt_parent i hi
      obtain ⟨y, hy, hyv⟩ := ih _ (hd ▸ hlt) (icosianParent i) rfl
      refine ⟨icosianGenUnit (icosianParentGen i) * y,
        Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_range_self _)) hy, ?_⟩
      rw [Submonoid.coe_mul, hyv, icosianGenUnit_coe, hpar]

/-- **Explicit description of `2I`.** A unit quaternion lies in the binary icosahedral group iff
it is one of the 120 listed quaternions `icosianElt i`. -/
theorem mem_binaryIcosahedralGroup_iff (x : unitary ℍ) :
    x ∈ binaryIcosahedralGroup ↔ ∃ i, (x : ℍ) = icosianElt i := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      exact ⟨icosianGen c, icosianGenUnit_coe c⟩
    | one => exact ⟨119, by rw [icosianElt_one]; rfl⟩
    | mul y z _ _ hy hz =>
      obtain ⟨i, hi⟩ := hy
      obtain ⟨j, hj⟩ := hz
      obtain ⟨k, hk⟩ := icosianElt_mul_aux _ i j rfl
      exact ⟨k, by rw [Submonoid.coe_mul, hi, hj, hk]⟩
    | inv y _ hy =>
      obtain ⟨i, hi⟩ := hy
      exact ⟨icosianInv i, by rw [← Unitary.star_eq_inv, Unitary.coe_star, hi, star_icosianElt]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨y, hy, hyv⟩ := icosianElt_mem_aux _ i rfl
    have : x = y := Subtype.ext (hi.trans hyv.symm)
    exact this ▸ hy

private theorem icosianElt_mem (i : Fin 120) :
    ∃ x ∈ binaryIcosahedralGroup, (x : ℍ) = icosianElt i :=
  icosianElt_mem_aux _ i rfl

private noncomputable def icosianPoint (i : Fin 120) : binaryIcosahedralGroup :=
  ⟨Classical.choose (icosianElt_mem i), (Classical.choose_spec (icosianElt_mem i)).1⟩

private theorem icosianPoint_coe (i : Fin 120) :
    ((icosianPoint i : unitary ℍ) : ℍ) = icosianElt i :=
  (Classical.choose_spec (icosianElt_mem i)).2

/-- The enumeration of `2I` by `Fin 120`. -/
noncomputable def binaryIcosahedralEquiv : Fin 120 ≃ binaryIcosahedralGroup :=
  Equiv.ofBijective icosianPoint
    ⟨fun i j h => icosianElt_injective (by
        rw [← icosianPoint_coe, ← icosianPoint_coe, h]),
      fun γ => by
        obtain ⟨i, hi⟩ := (mem_binaryIcosahedralGroup_iff γ).mp γ.2
        exact ⟨i, Subtype.ext (Subtype.ext (by rw [icosianPoint_coe, hi]))⟩⟩

theorem binaryIcosahedralEquiv_coe (i : Fin 120) :
    ((binaryIcosahedralEquiv i : unitary ℍ) : ℍ) = icosianElt i :=
  icosianPoint_coe i

theorem card_binaryIcosahedralGroup : Nat.card binaryIcosahedralGroup = 120 := by
  rw [← Nat.card_congr binaryIcosahedralEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

noncomputable instance instFintypeBinaryIcosahedralGroup : Fintype binaryIcosahedralGroup :=
  Fintype.ofEquiv _ binaryIcosahedralEquiv

noncomputable instance instDecidableEqBinaryIcosahedralGroup :
    DecidableEq binaryIcosahedralGroup :=
  Classical.decEq _

/-- `(1 + x)/(1 - x)` at `x = v/4`, `v ∈ ℤ[√5]`. -/
private noncomputable def icoF (v : ℤ√5) : ℝ :=
  (1 + 4⁻¹ * sqrtFiveToReal v) / (1 - 4⁻¹ * sqrtFiveToReal v)

private theorem sqrt_five_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith [sqrt_five_sq]

private theorem icoF_values :
    icoF ⟨4, 0⟩ = 0 ∧ icoF ⟨-4, 0⟩ = 0 ∧ icoF ⟨0, 0⟩ = 1 ∧ icoF ⟨2, 0⟩ = 3 ∧
      icoF ⟨-2, 0⟩ = 1 / 3 ∧ icoF ⟨1, 1⟩ = 5 + 2 * Real.sqrt 5 ∧
      icoF ⟨-1, -1⟩ = 1 - 2 * Real.sqrt 5 / 5 ∧ icoF ⟨-1, 1⟩ = 1 + 2 * Real.sqrt 5 / 5 ∧
      icoF ⟨1, -1⟩ = 5 - 2 * Real.sqrt 5 := by
  obtain ⟨hlo, hhi⟩ := sqrt_five_bounds
  have hs := sqrt_five_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [icoF, sqrtFiveToReal_apply] <;> push_cast
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · rw [div_eq_iff (by nlinarith)]
    linear_combination (1 / 2 : ℝ) * hs
  · rw [div_eq_iff (by nlinarith)]
    linear_combination (1 / 10 : ℝ) * hs
  · rw [div_eq_iff (by nlinarith)]
    linear_combination (1 / 10 : ℝ) * hs
  · rw [div_eq_iff (by nlinarith)]
    linear_combination (1 / 2 : ℝ) * hs

/-- **Binary icosahedral cotangent defect.** For `2I` acting on `ℝ⁴ = ℍ` by `x ↦ x g⁻¹`
(the standard `SU(2)` action, complex orientation), the cotangent defect is `361/180`.  The
statement holds for every choice of the (subsingleton) `Fintype`/`DecidableEq` instances. -/
theorem cotangentDefect_binaryIcosahedral [Fintype binaryIcosahedralGroup]
    [DecidableEq binaryIcosahedralGroup] :
    cotangentDefect (quaternionRightAction.comp binaryIcosahedralGroup.subtype) = 361 / 180 := by
  rw [cotangentDefect_quaternionRightAction _ (Subgroup.subtype_injective _),
    Finset.sum_erase _ (by simp), Fintype.card_congr binaryIcosahedralEquiv.symm,
    Fintype.card_fin]
  rw [← Fintype.sum_equiv binaryIcosahedralEquiv
    (fun i => (1 + (icosianElt i).re) / (1 - (icosianElt i).re)) _
    (fun i => by simp [binaryIcosahedralEquiv_coe])]
  have hre : ∀ i, (1 + (icosianElt i).re) / (1 - (icosianElt i).re) =
      icoF (icosianData i).re := by
    intro i
    simp [icoF, icosianElt, icosianToReal]
  simp_rw [hre]
  have hmap : (List.ofFn fun i => icoF (icosianData i).re) =
      (List.ofFn fun i => (icosianData i).re).map icoF := by
    rw [List.map_ofFn]
    rfl
  rw [← List.sum_ofFn, hmap, icosianRe_check]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := icoF_values
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  push_cast
  ring

/-! ### The actual oriented round quotients -/

/-- The oriented round quotient `S³/D*_{4m}` of the binary dihedral action `x ↦ x g⁻¹`, built by the
existing oriented sphere-quotient construction of the project. -/
noncomputable def binaryDihedralSphereQuotient (m : ℕ) [NeZero m] :
    DifferentialGeometry.Topology.ConnectedClosedOrientedManifold 3 :=
  IndexTheory.orthogonalSphereQuotientManifold (quaternionRightAction.comp (binaryDihedralRep m))
    (det_quaternionRightAction_comp _)
    (quaternionRightAction_comp_free _ (binaryDihedralRep_injective m))

/-- The oriented round quotient `S³/2I` (Poincaré homology sphere) of the binary icosahedral
action `x ↦ x g⁻¹`, built by the existing oriented sphere-quotient construction. -/
noncomputable def binaryIcosahedralSphereQuotient :
    DifferentialGeometry.Topology.ConnectedClosedOrientedManifold 3 :=
  IndexTheory.orthogonalSphereQuotientManifold
    (quaternionRightAction.comp binaryIcosahedralGroup.subtype)
    (det_quaternionRightAction_comp _)
    (quaternionRightAction_comp_free _ (Subgroup.subtype_injective _))

end IndexTheory.SphericalCotangentDefect
