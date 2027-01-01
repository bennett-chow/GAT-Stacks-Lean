/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The linear algebra of the area and coarea Jacobians

Source: Geometric Measure Theory, "The area and coarea Jacobians"
(`geometric-measure-theory/jacobians.html`, items `#start`, `#two` (with its figure
`#coarea`), `#normal`, `#split` with the boxed formula `#product`, `#other`, `#solution`).

Throughout, matrices are real and `Aᵀ` is the transpose, which is the page's adjoint `A*` in
orthonormal bases. For `A : ℝᵐ → ℝⁿ` the page defines the area Jacobian
`J_m A = √det(AᵀA)` when `m ≤ n` and the coarea Jacobian `J_n A = √det(AAᵀ)` when `m ≥ n`.
This file proves the finite-dimensional matrix identities behind those definitions. It proves no
measure-theoretic statement: the volume formula `ℋᵐ(A(E)) = J_m A |E|`, the claim that the
perpendicular plane `(ker A)⊥` maximizes the volume factor, and the measurability of Jacobians
are not proved here.

* Worked example (`#start`, `#solution`). For `a : ℝ` let `B = !![2, 0, a; 0, 1, 0]`, the
  map `B(x, y, z) = (2x + az, y)`, and `Bᵀ`, the map `(u, v) ↦ (2u, v, au)`. Then
  `det((Bᵀ)ᵀ Bᵀ) = det(BBᵀ) = 4 + a²`, so the area Jacobian of `Bᵀ` equals the coarea Jacobian
  of `B`, while `det(BᵀB) = 0` (the Gram determinant in the larger dimension vanishes).
  With `b = √(4 + a²)`, the vectors `n = (2, 0, a)/b` and `k = (-a, 0, 2)/b` are orthonormal,
  `Bn = (b, 0)`, `Bk = 0` and `B(0, 1, 0) = (0, 1)`. For `Φ = (B, P)` with `P(x, y, z) = z`,
  `det Φ = 2`, `Φ(-a/2, 0, 1) = (0, 0, 1)`, and the fiber vector `(-a/2, 0, 1)` has Euclidean
  length `√(4 + a²)/2 = √det(BBᵀ) / |det Φ|`.
* Square case (`#two`): `√det(AAᵀ) = √det(AᵀA) = |det A|`.
* Block form (`#normal`, `#product`): for `A = [C 0]` we have `AAᵀ = CCᵀ`; for
  `Φ = [C 0; D E]` (the rows of `A` over the rows of `P = [D E]`) we have
  `det Φ = det C · det E` and `|det Φ| = √det(AAᵀ) · |det E|`.
* Fiber displacement (`#split`, after the box `#product`): if `det C ≠ 0` and
  `Φ(u, z) = (0, w)` then `u = 0` and `Ez = w`; if also `det E ≠ 0` then `z = E⁻¹w` and
  `|det E⁻¹| = √det(AAᵀ) / |det Φ|`.
* Sign and rank (`#two`, figure `#coarea`, `#normal`; the sign is implicit in the page's
  square root): `0 ≤ det(AAᵀ)` for every real `A`; `det(AAᵀ) = 0`
  whenever `Aᵀ` has a nonzero kernel vector; `det(AAᵀ) = 0` when `rank A` is less than the
  number of rows and `det(AᵀA) = 0` when it is less than the number of columns; for a single
  row (`n = 1`), `det(AAᵀ) = ∑ⱼ A₀ⱼ²`, the squared length of the gradient.

The page's notion of an orthonormal basis adapted to `(ker A)⊥ ⊕ ker A` is not formalized; the
block results take the block form `A = [C 0]` as their input.
-/

namespace RicciFlow.MeasureTheory.CoareaJacobianBlocks

open Matrix

/-- The worked example of `#start`. Let `B = !![2, 0, a; 0, 1, 0]`, the map
`B(x, y, z) = (2x + az, y)` from space to the plane, and let `M = !![2, 0; 0, 1; a, 0]`, the map
`(u, v) ↦ (2u, v, au)`. Then `M = Bᵀ`; the area Gram determinant `det(MᵀM)` and the coarea
Gram determinant `det(BBᵀ)` both equal `4 + a²`, so `J₂M = J₂B = √(4 + a²)`; and the Gram
determinant in the larger dimension, `det(BᵀB)` (a `3 × 3` matrix of rank two), is zero. No
hypothesis on `a` is needed. -/
theorem worked_example_jacobians (a : ℝ) :
    (!![2, 0; 0, 1; a, 0] : Matrix (Fin 3) (Fin 2) ℝ) =
        (!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)ᵀ ∧
      ((!![2, 0; 0, 1; a, 0] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ * !![2, 0; 0, 1; a, 0]).det =
        4 + a ^ 2 ∧
      ((!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * (!![2, 0, a; 0, 1, 0])ᵀ).det =
        4 + a ^ 2 ∧
      ((!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)ᵀ * !![2, 0, a; 0, 1, 0]).det = 0 := by
  have h1 : (!![2, 0; 0, 1; a, 0] : Matrix (Fin 3) (Fin 2) ℝ)ᵀ * !![2, 0; 0, 1; a, 0] =
      !![4 + a ^ 2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  have h2 : (!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * (!![2, 0, a; 0, 1, 0])ᵀ =
      !![4 + a ^ 2, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
    ring
  have h3 : (!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ)ᵀ * !![2, 0, a; 0, 1, 0] =
      !![4, 0, 2 * a; 0, 1, 0; 2 * a, 0, a ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [h1, Matrix.det_fin_two_of]
    ring
  · rw [h2, Matrix.det_fin_two_of]
    ring
  · rw [h3, Matrix.det_fin_three]
    simp
    ring

/-- The orthonormal frame of `#start`. Put `b = √(4 + a²)` (hypothesis `hb`). The unit normal
`n = (2, 0, a)/b` and the unit fiber direction `k = (-a, 0, 2)/b` satisfy `Bn = (b, 0)` and
`Bk = 0`, while the `y`-direction `(0, 1, 0)` maps to `(0, 1)`. The last three conjuncts say
that `n` and `k` are unit vectors and that they are perpendicular. On the page these identities
show that the normal area factor of `B` is `b`; that area statement is not proved here. Both
`b² = 4 + a²` and `b ≠ 0` come from `hb`. -/
theorem worked_example_normal_frame (a b : ℝ) (hb : b = Real.sqrt (4 + a ^ 2)) :
    (!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ ![2 / b, 0, a / b] = ![b, 0] ∧
      (!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ ![-a / b, 0, 2 / b] = 0 ∧
      (!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) *ᵥ ![0, 1, 0] = ![0, 1] ∧
      ![2 / b, 0, a / b] ⬝ᵥ ![2 / b, 0, a / b] = 1 ∧
      ![-a / b, 0, 2 / b] ⬝ᵥ ![-a / b, 0, 2 / b] = 1 ∧
      ![2 / b, 0, a / b] ⬝ᵥ ![-a / b, 0, 2 / b] = 0 := by
  have hb2 : b ^ 2 = 4 + a ^ 2 := by
    rw [hb, Real.sq_sqrt (by positivity)]
  have hb0 : b ≠ 0 := by
    rw [hb]
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
      linarith
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]
    field_simp
    linarith
  · simp [dotProduct, Fin.sum_univ_three]
    field_simp
    linarith
  · simp [dotProduct, Fin.sum_univ_three]
    field_simp
    ring

/-- The exercise after the box `#product` and its answer `#solution`. Let
`Φ = !![2, 0, a; 0, 1, 0; 0, 0, 1]`, the square map `v ↦ (Bv, Pv)` with `P(x, y, z) = z`. Then
`det Φ = 2`; the vector `v = (-a/2, 0, 1)` satisfies `Φv = (0, 0, 1)`, that is `Bv = 0` and
`Pv = 1`, so `v` is the displacement along the fiber produced by one unit of the last
coordinate; its Euclidean length `√(∑ᵢ vᵢ²)` equals `√(4 + a²)/2`, which is the ratio
`√det(BBᵀ) / |det Φ| = J₂B / |det Φ|`. No hypothesis on `a` is needed. -/
theorem worked_example_fiber (a : ℝ) :
    (!![2, 0, a; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 2 ∧
      (!![2, 0, a; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![-a / 2, 0, 1] =
        ![0, 0, 1] ∧
      Real.sqrt (∑ i, ![-a / 2, 0, 1] i ^ 2) = Real.sqrt (4 + a ^ 2) / 2 ∧
      Real.sqrt (∑ i, ![-a / 2, 0, 1] i ^ 2) =
        Real.sqrt ((!![2, 0, a; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) *
            (!![2, 0, a; 0, 1, 0])ᵀ).det /
          |(!![2, 0, a; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det| := by
  have hdet : (!![2, 0, a; 0, 1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 2 := by
    rw [Matrix.det_fin_three]
    simp
  have hsum : (∑ i, ![-a / 2, 0, 1] i ^ 2) = (Real.sqrt (4 + a ^ 2) / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_three]
    ring
  have hlen : Real.sqrt (∑ i, ![-a / 2, 0, 1] i ^ 2) = Real.sqrt (4 + a ^ 2) / 2 := by
    rw [hsum, Real.sqrt_sq (by positivity)]
  refine ⟨hdet, ?_, hlen, ?_⟩
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [hlen, (worked_example_jacobians a).2.2.1, hdet, abs_two]

/-- Square case (`#two`): when `m = n` both Jacobians equal the absolute determinant,
`√det(AAᵀ) = √det(AᵀA) = |det A|`. This uses `det(AB) = det A · det B`,
`det Aᵀ = det A` and `√(x²) = |x|`; there are no hypotheses. -/
theorem sqrt_det_mul_transpose_of_square {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) :
    Real.sqrt (A * Aᵀ).det = |A.det| ∧ Real.sqrt (Aᵀ * A).det = |A.det| := by
  constructor
  · rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
  · rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- Block form (`#normal`): if `A = [C 0]`, i.e. the columns of `A` indexed by the kernel
coordinates vanish, then `AAᵀ = CCᵀ`. Here `C` is any `n × p` real matrix and the zero block has
`k` columns; `C` need not be square. -/
theorem fromCols_zero_mul_transpose {n p k : Type*} [Fintype p] [Fintype k]
    (C : Matrix n p ℝ) :
    Matrix.fromCols C (0 : Matrix n k ℝ) * (Matrix.fromCols C (0 : Matrix n k ℝ))ᵀ =
      C * Cᵀ := by
  rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero]

/-- Block determinant (`#split`): the square map `Φ = (A, P)` whose top rows are `A = [C 0]` and
whose bottom rows are `P = [D E]` is the block lower-triangular matrix `[C 0; D E]`, so
`det Φ = det C · det E`. The blocks `C` and `E` are square; there are no other hypotheses. -/
theorem det_fromRows_fromCols {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (C : Matrix n n ℝ) (D : Matrix k n ℝ) (E : Matrix k k ℝ) :
    (Matrix.fromRows (Matrix.fromCols C 0) (Matrix.fromCols D E)).det = C.det * E.det := by
  rw [Matrix.fromRows_fromCols_eq_fromBlocks, Matrix.det_fromBlocks_zero₁₂]

/-- Normal and tangential factors (`#product`): with `A = [C 0]`, `P = [D E]` and
`Φ = (A, P)`, `|det Φ| = J_n A · |det E|` where `J_n A = √det(AAᵀ)` is the coarea Jacobian.
It combines `det Φ = det C · det E`, `AAᵀ = CCᵀ` and `√det(CCᵀ) = |det C|`. No invertibility
hypothesis is needed. -/
theorem abs_det_eq_coareaJacobian_mul {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (C : Matrix n n ℝ) (D : Matrix k n ℝ) (E : Matrix k k ℝ) :
    |(Matrix.fromRows (Matrix.fromCols C 0) (Matrix.fromCols D E)).det| =
      Real.sqrt (Matrix.fromCols C (0 : Matrix n k ℝ) *
          (Matrix.fromCols C (0 : Matrix n k ℝ))ᵀ).det *
        |E.det| := by
  rw [det_fromRows_fromCols, fromCols_zero_mul_transpose,
    (sqrt_det_mul_transpose_of_square C).1, abs_mul]

/-- Fiber displacement (`#split`, after `#product`): write a displacement as `(u, z)`, with
`u` the component perpendicular to the kernel and `z` the kernel component. If `Φ(u, z) = (0, w)`
for `Φ = [C 0; D E]`, the two block rows read `Cu = 0` and `Du + Ez = w`. The hypothesis
`det C ≠ 0` forces `u = 0`, and then `Ez = w`. (On the page `det C ≠ 0` holds because `A` is
onto; that is not proved here.) Without `hC` the conclusion fails: for `C = 0` every `u`
satisfies `Cu = 0` (see the checks file). -/
theorem fiber_displacement {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (C : Matrix n n ℝ) (D : Matrix k n ℝ) (E : Matrix k k ℝ) (hC : C.det ≠ 0)
    {u : n → ℝ} {z w : k → ℝ}
    (h : Matrix.fromRows (Matrix.fromCols C 0) (Matrix.fromCols D E) *ᵥ Sum.elim u z =
      Sum.elim (0 : n → ℝ) w) :
    u = 0 ∧ E *ᵥ z = w := by
  rw [Matrix.fromRows_fromCols_eq_fromBlocks, Matrix.fromBlocks_mulVec] at h
  have h1 : C *ᵥ u = 0 := by
    ext i
    simpa using congrFun h (Sum.inl i)
  have h2 : D *ᵥ u + E *ᵥ z = w := by
    ext i
    simpa using congrFun h (Sum.inr i)
  have hu : u = 0 := by
    by_contra hu
    exact hC (Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, h1⟩)
  subst hu
  refine ⟨rfl, ?_⟩
  simpa using h2

/-- Fiber coordinates (`#split`, after `#product`): if moreover `det E ≠ 0` (hypothesis
`hE`), the kernel component is `z = E⁻¹w`, so `w ↦ Φ⁻¹(0, w)` is the linear map `E⁻¹` in kernel
coordinates. Its volume factor satisfies `|det E⁻¹| = J_n A / |det Φ|` with `J_n A = √det(AAᵀ)`.
The hypothesis `hC` gives `u = 0` and makes `J_n A = |det C|` nonzero, so it cancels in the ratio;
`hE` is used to invert `E`. -/
theorem fiber_displacement_inv {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    [DecidableEq k] (C : Matrix n n ℝ) (D : Matrix k n ℝ) (E : Matrix k k ℝ)
    (hC : C.det ≠ 0) (hE : E.det ≠ 0) {u : n → ℝ} {z w : k → ℝ}
    (h : Matrix.fromRows (Matrix.fromCols C 0) (Matrix.fromCols D E) *ᵥ Sum.elim u z =
      Sum.elim (0 : n → ℝ) w) :
    u = 0 ∧ z = E⁻¹ *ᵥ w ∧
      |E⁻¹.det| =
        Real.sqrt (Matrix.fromCols C (0 : Matrix n k ℝ) *
            (Matrix.fromCols C (0 : Matrix n k ℝ))ᵀ).det /
          |(Matrix.fromRows (Matrix.fromCols C 0) (Matrix.fromCols D E)).det| := by
  obtain ⟨hu, hz⟩ := fiber_displacement C D E hC h
  have hEu : IsUnit E.det := isUnit_iff_ne_zero.2 hE
  have hinv : E⁻¹.det = (E.det)⁻¹ :=
    eq_inv_of_mul_eq_one_left (Matrix.det_nonsing_inv_mul_det E hEu)
  have hCabs : |C.det| ≠ 0 := abs_ne_zero.2 hC
  refine ⟨hu, ?_, ?_⟩
  · rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul E hEu, Matrix.one_mulVec]
  · rw [fromCols_zero_mul_transpose, (sqrt_det_mul_transpose_of_square C).1,
      det_fromRows_fromCols, hinv, abs_inv, abs_mul, ← div_div, div_self hCabs, one_div]

/-- Sign (implicit in `#two`): for every real `n × m` matrix `A`, `0 ≤ det(AAᵀ)`, so the
square root in the coarea Jacobian `√det(AAᵀ)` is taken of a nonnegative number. The reason is that
`AAᵀ` is positive semidefinite; no hypothesis on `A` is needed. -/
theorem det_mul_transpose_nonneg {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n m ℝ) : 0 ≤ (A * Aᵀ).det := by
  have h := Matrix.posSemidef_self_mul_conjTranspose A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.det_nonneg

/-- Kernel argument (`#normal`): if `Aᵀ` has a nonzero kernel vector `y` (hypotheses `hy` and
`hAy`), then `(AAᵀ)y = A(Aᵀy) = 0`, so `det(AAᵀ) = 0` and the coarea Jacobian vanishes. -/
theorem det_mul_transpose_eq_zero_of_mulVec {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] (A : Matrix n m ℝ) {y : n → ℝ} (hy : y ≠ 0) (hAy : Aᵀ *ᵥ y = 0) :
    (A * Aᵀ).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.1
    ⟨y, hy, by rw [← Matrix.mulVec_mulVec, hAy, Matrix.mulVec_zero]⟩

/-- Rank (figure `#coarea` in `#two`, in a stronger form): each Gram determinant vanishes when
the rank is below its size. If `rank A` is less than the number `n` of rows then `det(AAᵀ) = 0`,
and if it is less than the number `m` of columns then `det(AᵀA) = 0`. The reason is `rank(AAᵀ) ≤
rank A` and `rank(AᵀA) ≤ rank A`, while an invertible square matrix has full rank. -/
theorem det_gram_eq_zero_of_rank_lt {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix n m ℝ) :
    (A.rank < Fintype.card n → (A * Aᵀ).det = 0) ∧
      (A.rank < Fintype.card m → (Aᵀ * A).det = 0) := by
  constructor
  · intro hr
    by_contra hd
    have hfull := Matrix.rank_of_isUnit (A * Aᵀ)
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
    have hle := Matrix.rank_mul_le_left A Aᵀ
    omega
  · intro hr
    by_contra hd
    have hfull := Matrix.rank_of_isUnit (Aᵀ * A)
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
    have hle := Matrix.rank_mul_le_right Aᵀ A
    omega

/-- One row (`#other`, last paragraph): for a `1 × m` matrix `A`, the row of partial derivatives
of a scalar function, `det(AAᵀ) = ∑ⱼ A₀ⱼ²`, so the coarea Jacobian is the length of the
gradient. No hypothesis is needed. -/
theorem det_mul_transpose_row {m : Type*} [Fintype m] (A : Matrix (Fin 1) m ℝ) :
    (A * Aᵀ).det = ∑ j, A 0 j ^ 2 := by
  rw [Matrix.det_unique]
  simp [Matrix.mul_apply, sq]

end RicciFlow.MeasureTheory.CoareaJacobianBlocks
