/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Li–Li inequality for families of symmetric matrices

Let `A₁, …, A_k` be real symmetric `n × n` matrices. Write `⟨X, Y⟩ = tr (Xᵀ Y)` for the
Frobenius inner product, `|X|² = tr (Xᵀ X)` for the squared Frobenius norm, and
`[X, Y] = X Y - Y X` for the commutator. The **Li–Li inequality** states
`∑_{α,β} (⟨A_α, A_β⟩² + |[A_α, A_β]|²) ≤ (3/2) S²`, where `S = ∑_α |A_α|²`.
In mean curvature flow of higher codimension the `A_α` are the components of the second
fundamental form in an orthonormal normal frame, `S = |A|²`, and the left side is the
reaction term in the evolution of `|A|²`. Source: the Differential Geometry Stacks page
`mean-curvature-flow/curvature/sum` (result), after A.-M. Li and J. Li, Arch. Math. 58 (1992).

## Proof

1. *Change of normal frame.* Replacing the family by `B_β = ∑_a O_{βa} A_a` with `O`
   orthogonal leaves both sides unchanged (`sum_bilin_mix`). Choosing `O` from the spectral
   theorem for the Gram matrix `G_{ab} = ⟨A_a, A_b⟩` makes the `B_β` pairwise orthogonal.
2. *Row estimate.* For symmetric `X` and an orthogonal family `B_β` with `|B_β|² ≤ M`,
   `∑_β |[X, B_β]|² ≤ |X|² (∑_β |B_β|² + M)` (`sum_norm_commutator_le`). Diagonalize
   `X = diag λ`; then `|[X, B]|² = ∑ᵢⱼ (λᵢ - λⱼ)² Bᵢⱼ²`. Bessel's inequality bounds each
   off-diagonal weight `2 ∑_β (B_β)ᵢⱼ²` by `M`, and a Schur row-sum test for the edge vectors
   `eᵢ - eⱼ` (`gap_sum_le`) shows that the gaps `(λᵢ - λⱼ)²` exceed `|λ|²` by a total of at
   most `|λ|²`.
3. *Assembly.* Take `p` with `|B_p|²` largest. Use `M = S - s_p` in row `p` and `M = s_p` in
   the other rows. The total is at most `S² + 2 s_p (S - s_p) ≤ (3/2) S²`.

The finite-sum steps follow the published Lean steps of the Stacks page
(`CurvatureReaction.lean`: `reaction_pair`, `reaction_gram`, `reaction_frame`,
`reaction_subset`, `reaction_weighted`, `reaction_total`), adapted here to a vector `x` of any
length. The change of frame, the diagonalization and the matrix identities are new here.
-/

open Matrix
open scoped RealInnerProductSpace

namespace RicciFlow.MeanCurvatureFlow.LiLi

section Hilbert

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The elementary inequality `2ab·c ≤ (a² + b²)|c|`, which controls one off-diagonal term of a
Gram quadratic form. -/
theorem two_mul_le_abs (a b c : ℝ) :
    2 * (a * (b * c)) ≤ a ^ 2 * |c| + b ^ 2 * |c| := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg (sq_nonneg (a - b)) h]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a + b)) h]

/-- Schur's row-sum test for a finite family `v i` in a real inner product space: if every
absolute row sum `∑ⱼ |⟪vᵢ, vⱼ⟫|` of the Gram matrix is at most `D`, then
`‖∑ aᵢ vᵢ‖² ≤ D ∑ aᵢ²`. -/
theorem inner_sum_smul_le (s : Finset ι) (v : ι → E) (a : ι → ℝ) (D : ℝ)
    (hd : ∀ i ∈ s, ∑ j ∈ s, |⟪v i, v j⟫| ≤ D) :
    ⟪∑ i ∈ s, a i • v i, ∑ i ∈ s, a i • v i⟫ ≤ D * ∑ i ∈ s, a i ^ 2 := by
  let G (i j : ι) := a i ^ 2 * |⟪v i, v j⟫|
  have bound : (∑ i ∈ s, ∑ j ∈ s, G i j) ≤ D * ∑ i ∈ s, a i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    dsimp [G]
    rw [← Finset.mul_sum, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hd i hi) (sq_nonneg _)
  have other : (∑ i ∈ s, ∑ j ∈ s, G j i) ≤ D * ∑ i ∈ s, a i ^ 2 := by
    rw [Finset.sum_comm]
    exact bound
  have aux :
      2 * ⟪∑ i ∈ s, a i • v i, ∑ i ∈ s, a i • v i⟫ ≤
      (∑ i ∈ s, ∑ j ∈ s, G i j) + ∑ i ∈ s, ∑ j ∈ s, G j i := by
    rw [sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [G]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (v i) (v j)]
    exact two_mul_le_abs _ _ _
  linarith

/-- Dual form of the row-sum test (a Bessel-type inequality): if every absolute Gram row sum
of the family `v` is at most `D ≥ 0`, then `∑ᵢ ⟪vᵢ, x⟫² ≤ D ‖x‖²` for every vector `x`.
For an orthogonal family with `‖vᵢ‖² ≤ D` this is Bessel's inequality scaled by `D`. -/
theorem sum_inner_sq_le (s : Finset ι) (v : ι → E) (x : E) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ i ∈ s, ∑ j ∈ s, |⟪v i, v j⟫| ≤ D) :
    ∑ i ∈ s, ⟪v i, x⟫ ^ 2 ≤ D * ⟪x, x⟫ := by
  set S := ∑ i ∈ s, ⟪v i, x⟫ ^ 2 with hS
  have eq : ⟪∑ i ∈ s, ⟪v i, x⟫ • v i, x⟫ = S := by
    simp only [hS, sum_inner, real_inner_smul_left, sq]
  have h := real_inner_mul_inner_self_le (∑ i ∈ s, ⟪v i, x⟫ • v i) x
  rw [eq] at h
  have hg := inner_sum_smul_le s v (fun i ↦ ⟪v i, x⟫) D hd
  have hx : 0 ≤ ⟪x, x⟫ := real_inner_self_nonneg
  rcases (show 0 ≤ S from Finset.sum_nonneg fun i _ ↦ sq_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : S * S ≤ (D * S) * ⟪x, x⟫ := h.trans (mul_le_mul_of_nonneg_right hg hx)
    nlinarith

/-- For a family of vectors with `‖vᵢ‖² = 2` and `|⟪vᵢ, vⱼ⟫| ≤ 1` (`i ≠ j`), the total excess
`∑ᵢ (⟪vᵢ, x⟫² - ‖x‖²)` over any finite index set is at most `‖x‖²`. The Gram row sums are at
most `#s + 1`, and `sum_inner_sq_le` applies. -/
theorem sum_inner_sq_sub_le (s : Finset ι) (v : ι → E) (x : E)
    (hdiag : ∀ i ∈ s, ⟪v i, v i⟫ = 2)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |⟪v i, v j⟫| ≤ 1) :
    ∑ i ∈ s, (⟪v i, x⟫ ^ 2 - ⟪x, x⟫) ≤ ⟪x, x⟫ := by
  classical
  have bound : ∑ i ∈ s, ⟪v i, x⟫ ^ 2 ≤ (s.card + (1 : ℝ)) * ⟪x, x⟫ := by
    refine sum_inner_sq_le s v x _ (by positivity) ?_
    intro i hi
    calc ∑ j ∈ s, |⟪v i, v j⟫| ≤ ∑ j ∈ s, ((1 : ℝ) + if i = j then 1 else 0) := by
           apply Finset.sum_le_sum
           intro j hj
           by_cases hij : i = j
           · subst j
             rw [hdiag i hi, abs_of_pos zero_lt_two]
             norm_num
           · simpa [hij] using hoff i hi j hj hij
         _ = s.card + (1 : ℝ) := by simp [Finset.sum_add_distrib, hi]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Weighted excess estimate. For vectors as in `sum_inner_sq_sub_le` and weights
`0 ≤ wᵢ ≤ M`, `∑ᵢ ⟪vᵢ, x⟫² wᵢ ≤ ‖x‖² (∑ᵢ wᵢ + M)`. Only the indices with positive excess
`⟪vᵢ, x⟫² > ‖x‖²` are charged the weight bound `M`, and their total excess is at most `‖x‖²`. -/
theorem sum_inner_sq_mul_le (s : Finset ι) (v : ι → E) (x : E)
    (hdiag : ∀ i ∈ s, ⟪v i, v i⟫ = 2)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |⟪v i, v j⟫| ≤ 1)
    (w : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ M) :
    ∑ i ∈ s, ⟪v i, x⟫ ^ 2 * w i ≤ ⟪x, x⟫ * ((∑ i ∈ s, w i) + M) := by
  classical
  let d := fun i ↦ ⟪v i, x⟫ ^ 2 - ⟪x, x⟫
  let u := s.filter fun i ↦ 0 < d i
  have us : u ⊆ s := Finset.filter_subset _ _
  have h : ∑ i ∈ u, d i ≤ ⟪x, x⟫ :=
    sum_inner_sq_sub_le u v x (fun i hi ↦ hdiag i (us hi))
      (fun i hi j hj ↦ hoff i (us hi) j (us hj))
  have est : ∑ i ∈ s, d i * w i ≤ ⟪x, x⟫ * M := by
    calc ∑ i ∈ s, d i * w i ≤ ∑ i ∈ s, if 0 < d i then d i * M else 0 := by
           apply Finset.sum_le_sum
           intro i hi
           split
           · exact mul_le_mul_of_nonneg_left (hw i hi).2 (le_of_lt ‹_›)
           · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ‹_›) (hw i hi).1
         _ = (∑ i ∈ u, d i) * M := by rw [Finset.sum_mul, Finset.sum_filter]
         _ ≤ ⟪x, x⟫ * M := mul_le_mul_of_nonneg_right h hM
  simp only [d, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at est
  linarith

end Hilbert

section EdgeVectors

variable {n : Type*} [Fintype n]

/-- The Euclidean inner product of two real coordinate vectors is `∑ᵢ xᵢ yᵢ`. -/
theorem inner_toLp_eq_sum (x y : n → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = ∑ i, x i * y i := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct]
  simp [mul_comm]

/-- The dot product of two edge vectors `e_a - e_b` and `e_c - e_d`. -/
theorem sum_edge_mul [DecidableEq n] (a b c d : n) :
    ∑ m, ((Pi.single a 1 - Pi.single b 1 : n → ℝ) m *
        (Pi.single c 1 - Pi.single d 1 : n → ℝ) m) =
      (if a = c then 1 else 0) - (if a = d then 1 else 0) - (if b = c then 1 else 0) +
        (if b = d then 1 else 0) := by
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  simp [Finset.sum_ite_eq, eq_comm]
  ring

/-- Split a double sum over `n × n` into the pairs with `e i < e j` (each with its mirror
image) and the diagonal, where `e` is an enumeration of `n`. -/
theorem sum_sum_eq_offDiag (e : n ≃ Fin (Fintype.card n)) (F : n → n → ℝ) :
    ∑ i, ∑ j, F i j =
      ∑ p ∈ Finset.univ.filter (fun p : n × n ↦ e p.1 < e p.2), (F p.1 p.2 + F p.2 p.1) +
        ∑ i, F i i := by
  classical
  have point : ∀ i j, F i j = (if e i < e j then F i j else 0) +
      (if e j < e i then F i j else 0) + (if i = j then F i j else 0) := by
    intro i j
    rcases lt_trichotomy (e i) (e j) with h | h | h
    · have : i ≠ j := fun hij ↦ by subst hij; exact lt_irrefl _ h
      simp [h, h.not_gt, this]
    · have : i = j := e.injective h
      subst this; simp
    · have : i ≠ j := fun hij ↦ by subst hij; exact lt_irrefl _ h
      simp [h, h.not_gt, this]
  have hlt : ∀ G : n → n → ℝ, ∑ i, ∑ j, (if e i < e j then G i j else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : n × n ↦ e p.1 < e p.2), G p.1 p.2 := by
    intro G
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  calc ∑ i, ∑ j, F i j = ∑ i, ∑ j, ((if e i < e j then F i j else 0) +
      (if e j < e i then F i j else 0) + (if i = j then F i j else 0)) := by
        simp_rw [← point]
    _ = ∑ i, ∑ j, (if e i < e j then F i j else 0) +
        ∑ i, ∑ j, (if e i < e j then F j i else 0) + ∑ i, F i i := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · congr 1
          rw [Finset.sum_comm]
        · simp
    _ = _ := by rw [hlt, hlt, ← Finset.sum_add_distrib]

/-- Eigenvalue-gap estimate. Let `λ : n → ℝ`, and let `W` be a symmetric nonnegative array with
`2 W i j ≤ M` off the diagonal. Then
`∑ᵢⱼ (λᵢ - λⱼ)² Wᵢⱼ ≤ |λ|² (∑ᵢⱼ Wᵢⱼ + M)`.
Proof: apply `sum_inner_sq_mul_le` to the edge vectors `e_i - e_j` (`i < j`), which have
squared length `2` and pairwise inner products `0` or `±1`, with `x = λ`. -/
theorem gap_sum_le (lam : n → ℝ) (W : n → n → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hW0 : ∀ i j, 0 ≤ W i j) (hWs : ∀ i j, W i j = W j i)
    (hWM : ∀ i j, i ≠ j → 2 * W i j ≤ M) :
    ∑ i, ∑ j, (lam i - lam j) ^ 2 * W i j ≤
      (∑ i, lam i ^ 2) * (∑ i, ∑ j, W i j + M) := by
  classical
  let e := Fintype.equivFin n
  set s := Finset.univ.filter (fun p : n × n ↦ e p.1 < e p.2) with hs
  let v : n × n → EuclideanSpace ℝ n :=
    fun p ↦ WithLp.toLp 2 (Pi.single p.1 1 - Pi.single p.2 1 : n → ℝ)
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 lam
  have hvv : ∀ p q : n × n, ⟪v p, v q⟫ =
      (if p.1 = q.1 then 1 else 0) - (if p.1 = q.2 then 1 else 0) -
        (if p.2 = q.1 then 1 else 0) + (if p.2 = q.2 then 1 else 0) := by
    intro p q
    simp only [v]
    rw [inner_toLp_eq_sum, sum_edge_mul]
  have hvx : ∀ p : n × n, ⟪v p, x⟫ = lam p.1 - lam p.2 := by
    intro p
    simp only [v, x]
    rw [inner_toLp_eq_sum]
    simp [Pi.single_apply, sub_mul]
  have hxx : ⟪x, x⟫ = ∑ i, lam i ^ 2 := by
    simp only [x]
    rw [inner_toLp_eq_sum]
    simp [sq]
  have hdiag : ∀ p ∈ s, ⟪v p, v p⟫ = 2 := by
    intro p hp
    have hne : p.1 ≠ p.2 := by
      intro h
      have := (Finset.mem_filter.mp hp).2
      rw [h] at this
      exact lt_irrefl _ this
    rw [hvv]
    simp [hne, hne.symm]
    norm_num
  have hoff : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → |⟪v p, v q⟫| ≤ 1 := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hpq
    have hab := (Finset.mem_filter.mp hp).2
    have hcd := (Finset.mem_filter.mp hq).2
    simp only at hab hcd
    rw [hvv]
    simp only
    split_ifs <;> subst_vars <;>
      simp_all only [ne_eq, Prod.forall, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id,
        id_eq, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, and_false,
        not_false_eq_true, and_self, not_true_eq_false, Prod.mk.injEq, and_true, sub_zero,
        add_zero, zero_sub, zero_add, sub_self, abs_one, abs_neg, abs_zero, zero_le_one,
        Std.le_refl, ge_iff_le]
    exact absurd hcd (lt_asymm hab)
  have key := sum_inner_sq_mul_le s v x hdiag hoff (fun p ↦ 2 * W p.1 p.2) M hM
    (fun p _ ↦ ⟨by have := hW0 p.1 p.2; positivity, hWM p.1 p.2 (by
      intro h
      have := (Finset.mem_filter.mp ‹p ∈ s›).2
      rw [h] at this
      exact lt_irrefl _ this)⟩)
  simp only [hvx, hxx] at key
  rw [sum_sum_eq_offDiag e (fun i j ↦ (lam i - lam j) ^ 2 * W i j),
    sum_sum_eq_offDiag e (fun i j ↦ W i j)]
  have h1 : ∑ p ∈ s, ((lam p.1 - lam p.2) ^ 2 * W p.1 p.2 + (lam p.2 - lam p.1) ^ 2 * W p.2 p.1) =
      ∑ p ∈ s, (lam p.1 - lam p.2) ^ 2 * (2 * W p.1 p.2) :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hWs p.2 p.1]; ring
  have h2 : ∑ p ∈ s, (W p.1 p.2 + W p.2 p.1) = ∑ p ∈ s, 2 * W p.1 p.2 :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hWs p.2 p.1]; ring
  have h3 : ∑ i, (lam i - lam i) ^ 2 * W i i = 0 := by simp
  have hL : 0 ≤ ∑ i, lam i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hd : 0 ≤ ∑ i, W i i := Finset.sum_nonneg fun i _ ↦ hW0 i i
  rw [h1, h2, h3]
  nlinarith [mul_nonneg hL hd]

end EdgeVectors

section DiagonalRow

variable {n ι : Type*} [Fintype n]

/-- The Frobenius inner product `⟨X, Y⟩ = tr (Xᵀ Y)` is the sum of the entrywise products. -/
theorem trace_transpose_mul_eq_sum (X Y : Matrix n n ℝ) :
    trace (Xᵀ * Y) = ∑ i, ∑ j, X i j * Y i j := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

/-- The squared Frobenius norm `tr (Xᵀ X)` is nonnegative. -/
theorem trace_transpose_mul_self_nonneg (X : Matrix n n ℝ) : 0 ≤ trace (Xᵀ * X) := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- The `(i, j)` entry of the commutator `[diag λ, B]` is `(λᵢ - λⱼ) Bᵢⱼ`. -/
theorem commutator_diagonal_apply [DecidableEq n] (lam : n → ℝ) (B : Matrix n n ℝ) (i j : n) :
    (diagonal lam * B - B * diagonal lam) i j = (lam i - lam j) * B i j := by
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring

/-- Bessel bound for one off-diagonal entry. Let `B β` (`β ∈ T`) be symmetric matrices, pairwise
orthogonal for the Frobenius inner product, with `|B β|² ≤ M`. Then for `i ≠ j`,
`2 ∑_β (B β)ᵢⱼ² ≤ M`. Test the family against `E = e_{ij} + e_{ji}`: `⟨B, E⟩ = 2 Bᵢⱼ` by
symmetry, and `|E|² = 2`. -/
theorem two_mul_sum_sq_apply_le (T : Finset ι) (B : ι → Matrix n n ℝ)
    (hB : ∀ β ∈ T, (B β).IsSymm)
    (horth : ∀ β ∈ T, ∀ γ ∈ T, β ≠ γ → trace ((B β)ᵀ * B γ) = 0)
    (M : ℝ) (hM : 0 ≤ M) (hBM : ∀ β ∈ T, trace ((B β)ᵀ * B β) ≤ M)
    (i j : n) (hij : i ≠ j) :
    2 * ∑ β ∈ T, B β i j ^ 2 ≤ M := by
  classical
  let vec : Matrix n n ℝ → EuclideanSpace ℝ (n × n) :=
    fun X ↦ WithLp.toLp 2 (fun p ↦ X p.1 p.2)
  have hvec : ∀ X Y, ⟪vec X, vec Y⟫ = trace (Xᵀ * Y) := by
    intro X Y
    simp only [vec]
    rw [inner_toLp_eq_sum, trace_transpose_mul_eq_sum, Fintype.sum_prod_type]
  let x : EuclideanSpace ℝ (n × n) :=
    WithLp.toLp 2 (Pi.single (i, j) 1 + Pi.single (j, i) 1 : n × n → ℝ)
  have hne : (i, j) ≠ (j, i) := fun h ↦ hij (Prod.ext_iff.mp h).1
  have hvx : ∀ β ∈ T, ⟪vec (B β), x⟫ = 2 * B β i j := by
    intro β hβ
    simp only [vec, x]
    rw [inner_toLp_eq_sum]
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, (hB β hβ).apply i j]
    ring
  have hxx : ⟪x, x⟫ = 2 := by
    simp only [x]
    rw [inner_toLp_eq_sum]
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, hne, hne.symm]
    norm_num
  have key := sum_inner_sq_le T (fun β ↦ vec (B β)) x M hM (by
    intro β hβ
    rw [Finset.sum_eq_single_of_mem β hβ (fun γ hγ hγβ ↦ by
      rw [hvec, horth β hβ γ hγ (Ne.symm hγβ), abs_zero])]
    rw [hvec, abs_of_nonneg (trace_transpose_mul_self_nonneg _)]
    exact hBM β hβ)
  rw [hxx, Finset.sum_congr rfl (fun β hβ ↦ by rw [hvx β hβ])] at key
  simp only [mul_pow, ← Finset.mul_sum] at key
  linarith

/-- The row estimate in a frame that diagonalizes the first matrix. For `D = diag λ` and a
Frobenius-orthogonal family of symmetric matrices `B β` (`β ∈ T`) with `|B β|² ≤ M`,
`∑_β |[D, B β]|² ≤ |λ|² (∑_β |B β|² + M)`. -/
theorem sum_norm_commutator_diagonal_le [DecidableEq n] (lam : n → ℝ) (T : Finset ι)
    (B : ι → Matrix n n ℝ) (hB : ∀ β ∈ T, (B β).IsSymm)
    (horth : ∀ β ∈ T, ∀ γ ∈ T, β ≠ γ → trace ((B β)ᵀ * B γ) = 0)
    (M : ℝ) (hM : 0 ≤ M) (hBM : ∀ β ∈ T, trace ((B β)ᵀ * B β) ≤ M) :
    ∑ β ∈ T, trace ((diagonal lam * B β - B β * diagonal lam)ᵀ *
        (diagonal lam * B β - B β * diagonal lam)) ≤
      (∑ i, lam i ^ 2) * (∑ β ∈ T, trace ((B β)ᵀ * B β) + M) := by
  let W : n → n → ℝ := fun i j ↦ ∑ β ∈ T, B β i j ^ 2
  have hL : ∑ β ∈ T, trace ((diagonal lam * B β - B β * diagonal lam)ᵀ *
        (diagonal lam * B β - B β * diagonal lam)) =
        ∑ i, ∑ j, (lam i - lam j) ^ 2 * W i j := by
    simp only [trace_transpose_mul_eq_sum, commutator_diagonal_apply, W, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  have hR : ∑ β ∈ T, trace ((B β)ᵀ * B β) = ∑ i, ∑ j, W i j := by
    simp only [trace_transpose_mul_eq_sum, W]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  rw [hL, hR]
  refine gap_sum_le lam W M hM (fun i j ↦ Finset.sum_nonneg fun β _ ↦ sq_nonneg _)
    (fun i j ↦ Finset.sum_congr rfl fun β hβ ↦ by rw [(hB β hβ).apply i j]) ?_
  intro i j hij
  exact two_mul_sum_sq_apply_le T B hB horth M hM hBM i j hij

end DiagonalRow

section OrthogonalFrames

/-- Spectral theorem in orthogonal form: a real symmetric matrix `G` has an orthogonal `Q`
(`Q Qᵀ = Qᵀ Q = 1`) with `Qᵀ G Q` diagonal. -/
theorem exists_orthogonal_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (G : Matrix m m ℝ) (hG : G.IsSymm) :
    ∃ Q : Matrix m m ℝ, Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 ∧ ∃ d : m → ℝ, Qᵀ * G * Q = diagonal d := by
  have hH : G.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hG
  have hst : ∀ M : Matrix m m ℝ, star M = Mᵀ := fun M ↦ by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨hH.eigenvectorUnitary, ?_, ?_, hH.eigenvalues, ?_⟩
  · rw [← hst, ← Unitary.coe_star]; exact Unitary.coe_mul_star_self _
  · rw [← hst, ← Unitary.coe_star]; exact Unitary.coe_star_mul_self _
  · have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, hst] at h
    rw [h]
    rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation by an orthogonal matrix commutes with `X, Y ↦ Xᵀ Y`. -/
theorem conj_transpose_mul_conj (Q X Y : Matrix n n ℝ) (hQ : Q * Qᵀ = 1) :
    (Qᵀ * X * Q)ᵀ * (Qᵀ * Y * Q) = Qᵀ * (Xᵀ * Y) * Q := by
  rw [transpose_mul, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Q Qᵀ, hQ, Matrix.one_mul]

/-- Trace is invariant under orthogonal conjugation. -/
theorem trace_conj (Q Z : Matrix n n ℝ) (hQ : Q * Qᵀ = 1) :
    trace (Qᵀ * Z * Q) = trace Z := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

/-- The Frobenius inner product is invariant under orthogonal conjugation `X ↦ Qᵀ X Q`. -/
theorem trace_transpose_mul_conj (Q X Y : Matrix n n ℝ) (hQ : Q * Qᵀ = 1) :
    trace ((Qᵀ * X * Q)ᵀ * (Qᵀ * Y * Q)) = trace (Xᵀ * Y) := by
  rw [conj_transpose_mul_conj Q X Y hQ, trace_conj Q _ hQ]

/-- Orthogonal conjugation commutes with the commutator. -/
theorem commutator_conj (Q X Y : Matrix n n ℝ) (hQ : Q * Qᵀ = 1) :
    (Qᵀ * X * Q) * (Qᵀ * Y * Q) - (Qᵀ * Y * Q) * (Qᵀ * X * Q) =
      Qᵀ * (X * Y - Y * X) * Q := by
  have h : ∀ U V : Matrix n n ℝ, (Qᵀ * U * Q) * (Qᵀ * V * Q) = Qᵀ * (U * V) * Q := by
    intro U V
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᵀ, hQ, Matrix.one_mul]
  rw [h, h, Matrix.mul_sub, Matrix.sub_mul]

omit [DecidableEq n] in
/-- Congruence `X ↦ Qᵀ X Q` preserves symmetry. -/
theorem isSymm_conj (Q X : Matrix n n ℝ) (hX : X.IsSymm) : (Qᵀ * X * Q).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, hX.eq, Matrix.mul_assoc]

/-- Orthogonal mixing preserves a sum of quadratic values. If `Oᵀ O = 1` and `b` is bilinear,
then `∑_α b(w_α, w_α) = ∑_a b(v_a, v_a)` for `w_α = ∑_a O_{αa} v_a`. This is the change of
orthonormal normal frame. -/
theorem sum_bilin_mix {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Fintype κ]
    [DecidableEq κ]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (O : Matrix κ κ ℝ) (hO : Oᵀ * O = 1) (v : κ → V) :
    ∑ α, b (∑ a, O α a • v a) (∑ c, O α c • v c) = ∑ a, b (v a) (v a) := by
  have hδ : ∀ a c, ∑ α, O α a * O α c = if a = c then 1 else 0 := by
    intro a c
    have := congrFun (congrFun hO a) c
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hexp : ∀ α, b (∑ a, O α a • v a) (∑ c, O α c • v c) =
      ∑ a, ∑ c, O α a * O α c * b (v a) (v c) := by
    intro α
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  simp only [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hδ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

end OrthogonalFrames

section RowEstimate

variable {n ι : Type*} [Fintype n]

/-- Assembly of the row bounds. Let `S = ∑ sᵢ` and let `p` be an index. If row `p` satisfies
`Rₚ ≤ sₚ S + sₚ (S - sₚ)` and every other row satisfies `Rᵢ ≤ sᵢ S + sᵢ sₚ`, then
`∑ Rᵢ ≤ (3/2) S²`, because the total is `S² + 2 sₚ (S - sₚ) ≤ S² + S²/2`. -/
theorem sum_le_three_halves_sq (I : Finset ι) (p : ι) (hp : p ∈ I)
    (s R : ι → ℝ) (S : ℝ) (hs : ∑ i ∈ I, s i = S)
    (h₁ : R p ≤ s p * S + s p * (S - s p))
    (h₂ : ∀ i ∈ I, i ≠ p → R i ≤ s i * S + s i * s p) :
    ∑ i ∈ I, R i ≤ 3 / 2 * S ^ 2 := by
  classical
  have rest : ∑ i ∈ I.erase p, s i = S - s p := by
    have h := Finset.add_sum_erase I s hp
    linarith
  have bound : ∑ i ∈ I.erase p, R i ≤ ∑ i ∈ I.erase p, (s i * S + s i * s p) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hne, hi'⟩ := Finset.mem_erase.mp hi
    exact h₂ i hi' hne
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, rest] at bound
  rw [← Finset.add_sum_erase I R hp]
  nlinarith [sq_nonneg (S - 2 * s p)]

/-- Row estimate (frame free). For a symmetric `X` and a Frobenius-orthogonal family of symmetric
matrices `B β` (`β ∈ T`) with `|B β|² ≤ M`,
`∑_β |[X, B β]|² ≤ |X|² (∑_β |B β|² + M)`.
Diagonalize `X` by an orthogonal `Q`; all quantities are invariant under conjugation by `Q`, and
`sum_norm_commutator_diagonal_le` applies. -/
theorem sum_norm_commutator_le (X : Matrix n n ℝ) (hX : X.IsSymm) (T : Finset ι)
    (B : ι → Matrix n n ℝ) (hB : ∀ β ∈ T, (B β).IsSymm)
    (horth : ∀ β ∈ T, ∀ γ ∈ T, β ≠ γ → trace ((B β)ᵀ * B γ) = 0)
    (M : ℝ) (hM : 0 ≤ M) (hBM : ∀ β ∈ T, trace ((B β)ᵀ * B β) ≤ M) :
    ∑ β ∈ T, trace ((X * B β - B β * X)ᵀ * (X * B β - B β * X)) ≤
      trace (Xᵀ * X) * (∑ β ∈ T, trace ((B β)ᵀ * B β) + M) := by
  classical
  obtain ⟨Q, hQ, -, d, hd⟩ := exists_orthogonal_diagonal X hX
  have key := sum_norm_commutator_diagonal_le d T (fun β ↦ Qᵀ * B β * Q)
    (fun β hβ ↦ isSymm_conj Q _ (hB β hβ))
    (fun β hβ γ hγ hne ↦ by
      rw [trace_transpose_mul_conj Q _ _ hQ]; exact horth β hβ γ hγ hne)
    M hM (fun β hβ ↦ by rw [trace_transpose_mul_conj Q _ _ hQ]; exact hBM β hβ)
  have e1 : ∀ β, trace ((diagonal d * (Qᵀ * B β * Q) - (Qᵀ * B β * Q) * diagonal d)ᵀ *
      (diagonal d * (Qᵀ * B β * Q) - (Qᵀ * B β * Q) * diagonal d)) =
      trace ((X * B β - B β * X)ᵀ * (X * B β - B β * X)) := by
    intro β
    rw [← hd, commutator_conj Q X (B β) hQ, trace_transpose_mul_conj Q _ _ hQ]
  have e2 : ∑ i, d i ^ 2 = trace (Xᵀ * X) := by
    calc ∑ i, d i ^ 2 = trace ((diagonal d)ᵀ * diagonal d) := by
          simp [diagonal_transpose, diagonal_mul_diagonal, trace_diagonal, sq]
      _ = trace (Xᵀ * X) := by rw [← hd, trace_transpose_mul_conj Q X X hQ]
  have e3 : ∀ β, trace ((Qᵀ * B β * Q)ᵀ * (Qᵀ * B β * Q)) = trace ((B β)ᵀ * B β) :=
    fun β ↦ trace_transpose_mul_conj Q _ _ hQ
  simp only [e1, e2, e3] at key
  exact key

/-- The Frobenius pairing `X, Y ↦ tr (Xᵀ Y)` as a bilinear map. -/
private noncomputable def frob : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ trace (Xᵀ * Y))
    (fun X X' Y ↦ by simp [transpose_add, Matrix.add_mul, trace_add])
    (fun c X Y ↦ by simp [transpose_smul, Matrix.smul_mul, trace_smul])
    (fun X Y Y' ↦ by simp [Matrix.mul_add, trace_add])
    (fun c X Y ↦ by simp [Matrix.mul_smul, trace_smul])

/-- Evaluation of the Frobenius pairing. -/
private theorem frob_apply (X Y : Matrix n n ℝ) : frob X Y = trace (Xᵀ * Y) := rfl

/-- The four-slot form `tr(XᵀY) tr(ZᵀW) + tr([X,Y]ᵀ [Z,W])`; its value at `(X, Y, X, Y)` is
one term of the Li–Li sum. -/
private noncomputable def quart (X Y Z W : Matrix n n ℝ) : ℝ :=
  trace (Xᵀ * Y) * trace (Zᵀ * W) + trace ((X * Y - Y * X)ᵀ * (Z * W - W * Z))

/-- `quart X · X ·` as a bilinear map. -/
private noncomputable def quartRight (X : Matrix n n ℝ) :
    Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Y W ↦ quart X Y X W)
    (fun Y Y' W ↦ by
      simp only [quart, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub]
      ring)
    (fun c Y W ↦ by
      simp only [quart, transpose_smul, transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub, trace_smul, trace_sub, smul_eq_mul, ← smul_sub]
      ring)
    (fun Y W W' ↦ by
      simp only [quart, transpose_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub]
      ring)
    (fun c Y W ↦ by
      simp only [quart, transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub, trace_smul, trace_sub, smul_eq_mul, ← smul_sub]
      ring)

/-- `quart · Y · Y` as a bilinear map. -/
private noncomputable def quartLeft (Y : Matrix n n ℝ) :
    Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Z ↦ quart X Y Z Y)
    (fun X X' Z ↦ by
      simp only [quart, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub]
      ring)
    (fun c X Z ↦ by
      simp only [quart, transpose_smul, transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub, trace_smul, trace_sub, smul_eq_mul, ← smul_sub]
      ring)
    (fun X Z Z' ↦ by
      simp only [quart, transpose_add, transpose_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, trace_add, trace_sub]
      ring)
    (fun c X Z ↦ by
      simp only [quart, transpose_smul, transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub, trace_smul, trace_sub, smul_eq_mul, ← smul_sub]
      ring)

end RowEstimate

section OrthogonalFamily

variable {n : Type*} [Fintype n]

/-- **Li–Li inequality for a Frobenius-orthogonal family.** If `B₁, …, B_k` are real symmetric
matrices with `tr (B_αᵀ B_β) = 0` for `α ≠ β`, then
`∑_{α,β} (⟨B_α, B_β⟩² + |[B_α, B_β]|²) ≤ (3/2) (∑_α |B_α|²)²`.
Choose `p` with `s_p = |B_p|²` largest. Row `α` equals `s_α² + ∑_{β≠α} |[B_α, B_β]|²`; the row
estimate is used with `M = S - s_p` for row `p` and `M = s_p` for the other rows. -/
theorem li_li_of_orthogonal {k : ℕ} (B : Fin k → Matrix n n ℝ) (hB : ∀ α, (B α).IsSymm)
    (horth : ∀ α β, α ≠ β → trace ((B α)ᵀ * B β) = 0) :
    ∑ α, ∑ β, (trace ((B α)ᵀ * B β) ^ 2 +
        trace ((B α * B β - B β * B α)ᵀ * (B α * B β - B β * B α))) ≤
      3 / 2 * (∑ α, trace ((B α)ᵀ * B α)) ^ 2 := by
  classical
  set s : Fin k → ℝ := fun α ↦ trace ((B α)ᵀ * B α) with hs_def
  set S := ∑ α, s α with hS_def
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · simp [Finset.univ_eq_empty, hS_def]
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  have hs0 : ∀ α, 0 ≤ s α := fun α ↦ trace_transpose_mul_self_nonneg _
  have hrow : ∀ α, ∑ β, (trace ((B α)ᵀ * B β) ^ 2 +
      trace ((B α * B β - B β * B α)ᵀ * (B α * B β - B β * B α))) =
      s α ^ 2 + ∑ β ∈ Finset.univ.erase α,
        trace ((B α * B β - B β * B α)ᵀ * (B α * B β - B β * B α)) := by
    intro α
    rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ α),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
    have h0 : ∑ β ∈ Finset.univ.erase α, trace ((B α)ᵀ * B β) ^ 2 = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ by
        rw [horth α β (Finset.ne_of_mem_erase hβ).symm]; ring
    rw [h0, sub_self]
    simp [hs_def]
  have hrest : ∀ α, ∑ β ∈ Finset.univ.erase α, s β = S - s α := fun α ↦ by
    have h := Finset.add_sum_erase Finset.univ s (Finset.mem_univ α)
    linarith
  have hcomm : ∀ α M, 0 ≤ M → (∀ β ∈ Finset.univ.erase α, s β ≤ M) →
      ∑ β ∈ Finset.univ.erase α,
        trace ((B α * B β - B β * B α)ᵀ * (B α * B β - B β * B α)) ≤
        s α * ((S - s α) + M) := by
    intro α M hM hBM
    rw [← hrest α]
    exact sum_norm_commutator_le (B α) (hB α) _ B (fun β _ ↦ hB β)
      (fun β _ γ _ hne ↦ horth β γ hne) M hM hBM
  refine sum_le_three_halves_sq Finset.univ p (Finset.mem_univ p) s _ S rfl ?_ ?_
  · rw [hrow p]
    have hM : 0 ≤ S - s p := by rw [← hrest p]; exact Finset.sum_nonneg fun β _ ↦ hs0 β
    have h := hcomm p (S - s p) hM (fun β hβ ↦ by
      rw [← hrest p]
      exact Finset.single_le_sum (fun γ _ ↦ hs0 γ) hβ)
    nlinarith
  · intro α _ hα
    rw [hrow α]
    have h := hcomm α (s p) (hs0 p) (fun β _ ↦ hp β (Finset.mem_univ β))
    nlinarith

end OrthogonalFamily

section LiLi

variable {n : Type*} [Fintype n]

/-- The Gram matrix of a mixed family `∑_a O_{βa} A_a` is `O G Oᵀ`. -/
theorem frob_mix {k : ℕ} (O : Matrix (Fin k) (Fin k) ℝ) (A : Fin k → Matrix n n ℝ)
    (β γ : Fin k) :
    trace ((∑ a, O β a • A a)ᵀ * ∑ c, O γ c • A c) =
      (O * Matrix.of (fun a c ↦ trace ((A a)ᵀ * A c)) * Oᵀ) β γ := by
  rw [← frob_apply]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, frob_apply, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- **Li–Li inequality.** For real symmetric `n × n` matrices `A₁, …, A_k`, with the Frobenius
inner product `⟨X, Y⟩ = tr (Xᵀ Y)` and norm `|X|² = tr (Xᵀ X)`,
`∑_{α,β} (⟨A_α, A_β⟩² + |A_α A_β - A_β A_α|²) ≤ (3/2) (∑_α |A_α|²)²`.
The constant `3/2` is sharp (two `2 × 2` Pauli-type matrices). Proof: an orthogonal change of
the family diagonalizes its Gram matrix and leaves both sides unchanged (`sum_bilin_mix`); then
`li_li_of_orthogonal` applies. Symmetry of each `A_α` is used in the Bessel step
`two_mul_sum_sq_apply_le` and in diagonalizing each matrix. -/
theorem li_li {k : ℕ} (A : Fin k → Matrix n n ℝ) (hA : ∀ α, (A α).IsSymm) :
    ∑ α, ∑ β, (trace ((A α)ᵀ * A β) ^ 2 +
        trace ((A α * A β - A β * A α)ᵀ * (A α * A β - A β * A α))) ≤
      3 / 2 * (∑ α, trace ((A α)ᵀ * A α)) ^ 2 := by
  classical
  let G : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun a c ↦ trace ((A a)ᵀ * A c)
  have hG : G.IsSymm := by
    ext a c
    simp only [G, transpose_apply, Matrix.of_apply]
    rw [← trace_transpose, transpose_mul, transpose_transpose]
  obtain ⟨Q, hQ, -, d, hd⟩ := exists_orthogonal_diagonal G hG
  have hO : Qᵀᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact hQ
  let B : Fin k → Matrix n n ℝ := fun β ↦ ∑ a, Qᵀ β a • A a
  have hB : ∀ β, (B β).IsSymm := by
    intro β
    unfold Matrix.IsSymm
    simp only [B, transpose_sum, transpose_smul, (hA _).eq]
  have horth : ∀ β γ, β ≠ γ → trace ((B β)ᵀ * B γ) = 0 := by
    intro β γ hne
    simp only [B]
    rw [frob_mix, transpose_transpose]
    change (Qᵀ * G * Q) β γ = 0
    rw [hd, diagonal_apply_ne _ hne]
  have hL : ∀ C : Fin k → Matrix n n ℝ, ∑ α, ∑ β, (trace ((C α)ᵀ * C β) ^ 2 +
      trace ((C α * C β - C β * C α)ᵀ * (C α * C β - C β * C α))) =
      ∑ α, ∑ β, quart (C α) (C β) (C α) (C β) := fun C ↦ by simp only [quart, sq]
  have hmixL : ∑ α, ∑ β, quart (B α) (B β) (B α) (B β) =
      ∑ a, ∑ b, quart (A a) (A b) (A a) (A b) := by
    calc ∑ α, ∑ β, quart (B α) (B β) (B α) (B β)
        = ∑ α, ∑ b, quart (B α) (A b) (B α) (A b) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          have := sum_bilin_mix (quartRight (B α)) Qᵀ hO A
          simpa only [quartRight, LinearMap.mk₂_apply] using this
      _ = ∑ b, ∑ α, quart (B α) (A b) (B α) (A b) := Finset.sum_comm
      _ = ∑ b, ∑ a, quart (A a) (A b) (A a) (A b) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have := sum_bilin_mix (quartLeft (A b)) Qᵀ hO A
          simpa only [quartLeft, LinearMap.mk₂_apply] using this
      _ = ∑ a, ∑ b, quart (A a) (A b) (A a) (A b) := Finset.sum_comm
  have hS : ∑ α, trace ((B α)ᵀ * B α) = ∑ a, trace ((A a)ᵀ * A a) := by
    have := sum_bilin_mix (frob (n := n)) Qᵀ hO A
    simpa only [frob_apply] using this
  rw [hL, ← hmixL, ← hS, ← hL]
  exact li_li_of_orthogonal B hB horth

end LiLi

end RicciFlow.MeanCurvatureFlow.LiLi
