/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The curvature tensor of constant sectional curvature at one point

Let `V` be a real inner product space; in the trace statements it is finite-dimensional, of
dimension `n`. For a real number `k`, the *constant-curvature tensor* is the four-linear form

  `R_k(x, y, z, w) = k (⟨x, w⟩⟨y, z⟩ − ⟨x, z⟩⟨y, w⟩)`.

**Sign convention.** We follow the shared convention of the pages:
`R(X, Y) = [∇_X, ∇_Y] − ∇_[X,Y]`, `R(x, y, z, w) = ⟨R(x, y) z, w⟩` and
`K(x, y) = R(x, y, y, x) / |x ∧ y|²`, with `|x ∧ y|² = |x|²|y|² − ⟨x, y⟩²`.
On the sphere of radius `1/√k` one has `R(x, y) z = k (⟨y, z⟩ x − ⟨x, z⟩ y)`; pairing with `w`
gives exactly `R_k` above. Then `R_k(x, y, y, x) = k (|x|²|y|² − ⟨x, y⟩²)`, so the unit sphere
has `K = +1`. The opposite sign `k (⟨x, z⟩⟨y, w⟩ − ⟨x, w⟩⟨y, z⟩)` belongs to the convention
`R_abcd = g(R(e_a, e_b) e_d, e_c)` and is not used here.

We prove:

1. `R_k` is an algebraic curvature tensor: linear in the first slot, skew in `(x, y)` and in
   `(z, w)`, symmetric under exchange of the pairs, and it satisfies the first Bianchi identity
   (`isAlgebraicCurvatureTensor_constCurvTensor`).
2. Its sectional curvature is `k` on every plane: `K(x, y) = k` for linearly independent `x, y`
   (`sectionalCurvature_constCurvTensor`).
3. For any orthonormal basis `e₁, …, eₙ`, the Ricci trace `Σᵢ R_k(eᵢ, x, y, eᵢ)` equals
   `(n − 1) k ⟨x, y⟩` (`ricciTrace_constCurvTensor`).
4. The scalar curvature `Σᵢ Ric(eᵢ, eᵢ)` equals `n (n − 1) k` (`scalarTrace_constCurvTensor`).
5. The algebraic core of Schur's theorem (`schur_pointwise`). Write
   `R₀(x, y) z = ⟨y, z⟩ x − ⟨x, z⟩ y`. If `n ≥ 3` and a linear form `λ` satisfies
   `λ(W) R₀(U, X) X + λ(U) R₀(X, W) X + λ(X) R₀(W, U) X = 0` for every orthonormal triple
   `(W, U, X)`, then `λ = 0`. On a manifold with `R = k R₀` pointwise, `∇R = dk ⊗ R₀` because
   `∇g = 0`, and the second Bianchi identity applied to `X` is the displayed hypothesis with
   `λ = dk`. That geometric input is not proved here; only the linear algebra after it is.
   The conclusion fails in dimension two, where there is no orthonormal triple.

Source: the Differential Geometry Stacks Project, `foundations/schur/` ("Pointwise constant
sectional curvature", "The one use of dimension at least three") and `foundations/ricci-trace/`
(ricciflow.org).

**Representation.** A tensor is a plain function `V → V → V → V → ℝ`. Multilinearity enters only
through the structure `IsAlgebraicCurvatureTensor`, which records additivity and homogeneity in
the first slot; the symmetries carry linearity to the other three slots. This keeps every
identity about `R_k` a ring identity among inner products. No manifold is built: the statements
are pointwise linear algebra, as on the pages.
-/

namespace RicciFlow.Geometry.ConstantCurvature

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The constant-curvature tensor `R_k(x, y, z, w) = k (⟨x, w⟩⟨y, z⟩ − ⟨x, z⟩⟨y, w⟩)`.
It is `⟨R(x, y) z, w⟩` for `R(x, y) z = k (⟨y, z⟩ x − ⟨x, z⟩ y)`, the curvature operator of the
sphere of radius `1/√k` in the convention `R(X, Y) = [∇_X, ∇_Y] − ∇_[X,Y]`. With this sign,
`R_k(x, y, y, x) = k |x ∧ y|²`, so the sectional curvature is `+k`. -/
def constCurvTensor (k : ℝ) (x y z w : V) : ℝ :=
  k * (⟪x, w⟫ * ⟪y, z⟫ - ⟪x, z⟫ * ⟪y, w⟫)

/-- An algebraic curvature tensor on `V`, given as a function of four vectors `R(x, y, z, w)`.
The fields are: additivity and homogeneity in the first slot; skew-symmetry in the first pair
and in the last pair; symmetry under exchange of the two pairs; and the first Bianchi identity
`R(x, y, z, w) + R(y, z, x, w) + R(z, x, y, w) = 0` (cyclic sum over the first three slots).
Linearity in the other slots follows from the symmetries. -/
structure IsAlgebraicCurvatureTensor (R : V → V → V → V → ℝ) : Prop where
  /-- Additivity in the first slot. -/
  add_left : ∀ x x' y z w, R (x + x') y z w = R x y z w + R x' y z w
  /-- Homogeneity in the first slot. -/
  smul_left : ∀ (a : ℝ) x y z w, R (a • x) y z w = a * R x y z w
  /-- Skew-symmetry in the first pair of slots. -/
  skew_left : ∀ x y z w, R y x z w = -R x y z w
  /-- Skew-symmetry in the last pair of slots. -/
  skew_right : ∀ x y z w, R x y w z = -R x y z w
  /-- Symmetry under exchange of the two pairs. -/
  pair_symm : ∀ x y z w, R z w x y = R x y z w
  /-- The first Bianchi identity. -/
  bianchi : ∀ x y z w, R x y z w + R y z x w + R z x y w = 0

/-- The squared area `|x ∧ y|² = |x|²|y|² − ⟨x, y⟩²` of the parallelogram spanned by `x` and `y`
(the Gram determinant). It is positive exactly when `x, y` are linearly independent. -/
def wedgeNormSq (x y : V) : ℝ := ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2

/-- The sectional curvature `K(x, y) = R(x, y, y, x) / |x ∧ y|²` of the plane spanned by `x, y`.
It is meaningful for linearly independent `x, y`; otherwise the denominator is `0` and Lean's
division returns `0`. -/
noncomputable def sectionalCurvature (R : V → V → V → V → ℝ) (x y : V) : ℝ :=
  R x y y x / wedgeNormSq x y

/-- The Ricci trace `Ric(x, y) = Σᵢ R(eᵢ, x, y, eᵢ)` in an orthonormal basis `e`. With the sign
convention of this file, an algebraic curvature tensor has `Ric(eⱼ, eⱼ) = Σ_{i ≠ j} K(eᵢ, eⱼ)`:
the term `i = j` vanishes by skew-symmetry, and `|eᵢ ∧ eⱼ|² = 1` for `i ≠ j`. -/
noncomputable def ricciTrace {ι : Type*} [Fintype ι] (R : V → V → V → V → ℝ)
    (e : OrthonormalBasis ι ℝ V) (x y : V) : ℝ :=
  ∑ i, R (e i) x y (e i)

/-- The scalar curvature `scal = Σᵢ Ric(eᵢ, eᵢ)` in an orthonormal basis `e`. -/
noncomputable def scalarTrace {ι : Type*} [Fintype ι] (R : V → V → V → V → ℝ)
    (e : OrthonormalBasis ι ℝ V) : ℝ :=
  ∑ i, ricciTrace R e (e i) (e i)

/-- `R_k` is an algebraic curvature tensor. Each field is a ring identity among inner products;
the first Bianchi identity is the cancellation of six terms. -/
theorem isAlgebraicCurvatureTensor_constCurvTensor (k : ℝ) :
    IsAlgebraicCurvatureTensor (constCurvTensor (V := V) k) where
  add_left x x' y z w := by
    simp only [constCurvTensor, inner_add_left]; ring
  smul_left a x y z w := by
    simp only [constCurvTensor, real_inner_smul_left]; ring
  skew_left x y z w := by
    simp only [constCurvTensor]; ring
  skew_right x y z w := by
    simp only [constCurvTensor]; ring
  pair_symm x y z w := by
    simp only [constCurvTensor, real_inner_comm x, real_inner_comm y]; ring
  bianchi x y z w := by
    simp only [constCurvTensor, real_inner_comm x y, real_inner_comm x z, real_inner_comm y z]
    ring

/-- `R_k(x, y, y, x) = k |x ∧ y|²`: the numerator of the sectional curvature. -/
theorem constCurvTensor_apply_self (k : ℝ) (x y : V) :
    constCurvTensor k x y y x = k * wedgeNormSq x y := by
  simp only [constCurvTensor, wedgeNormSq, real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

/-- Strict Cauchy–Schwarz: `|x ∧ y|² > 0` for linearly independent `x, y`.
Proof: with `p = |x|² y − ⟨x, y⟩ x` one has `|p|² = |x|² |x ∧ y|²`; independence gives `x ≠ 0`
and `p ≠ 0` (its coefficient of `y` is `|x|² ≠ 0`). -/
theorem wedgeNormSq_pos {x y : V} (h : LinearIndependent ℝ ![x, y]) : 0 < wedgeNormSq x y := by
  have hx : x ≠ 0 := by simpa using h.ne_zero 0
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  set p : V := ‖x‖ ^ 2 • y - ⟪x, y⟫ • x with hp
  have hp0 : p ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.mp h) (-⟪x, y⟫) (‖x‖ ^ 2)
      (by rw [neg_smul, ← h0, hp]; abel)
    exact hx2.ne' this.2
  have hpp : ‖p‖ ^ 2 = ‖x‖ ^ 2 * wedgeNormSq x y := by
    rw [← real_inner_self_eq_norm_sq, hp, wedgeNormSq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, real_inner_comm x y]
    ring
  have : 0 < ‖x‖ ^ 2 * wedgeNormSq x y := by rw [← hpp]; positivity
  exact pos_of_mul_pos_right this hx2.le

/-- The sectional curvature of `R_k` is `k` on every plane: `K(x, y) = k` whenever `x, y` are
linearly independent. Independence is used only to make the denominator `|x ∧ y|²` nonzero. -/
theorem sectionalCurvature_constCurvTensor (k : ℝ) (x y : V)
    (h : LinearIndependent ℝ ![x, y]) : sectionalCurvature (constCurvTensor k) x y = k := by
  rw [sectionalCurvature, constCurvTensor_apply_self, mul_div_cancel_right₀ _
    (wedgeNormSq_pos h).ne']

/-- The Ricci trace of `R_k` is `(n − 1) k ⟨x, y⟩`, where `n = dim V`, for any orthonormal basis.
The two terms of `R_k(eᵢ, x, y, eᵢ) = k (⟨eᵢ, eᵢ⟩⟨x, y⟩ − ⟨eᵢ, y⟩⟨x, eᵢ⟩)` sum to `n k ⟨x, y⟩`
(each `⟨eᵢ, eᵢ⟩ = 1`) and `k ⟨x, y⟩` (Parseval, `OrthonormalBasis.sum_inner_mul_inner`). -/
theorem ricciTrace_constCurvTensor {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (k : ℝ) (x y : V) :
    ricciTrace (constCurvTensor k) e x y = ((Module.finrank ℝ V : ℝ) - 1) * k * ⟪x, y⟫ := by
  have hn : (Module.finrank ℝ V : ℝ) = Fintype.card ι := by
    rw [Module.finrank_eq_card_basis e.toBasis]
  have hpars := e.sum_inner_mul_inner x y
  simp only [ricciTrace, constCurvTensor, real_inner_self_eq_norm_sq, e.orthonormal.1, one_pow,
    one_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hn]
  have : ∑ i, ⟪x, e i⟫ * ⟪e i, y⟫ = ∑ i, ⟪e i, y⟫ * ⟪x, e i⟫ := by
    simp only [mul_comm]
  rw [← this, hpars]
  ring

/-- The scalar curvature of `R_k` is `n (n − 1) k`, where `n = dim V`, for any orthonormal basis:
sum `Ric(eᵢ, eᵢ) = (n − 1) k` over the `n` basis vectors. -/
theorem scalarTrace_constCurvTensor {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V)
    (k : ℝ) :
    scalarTrace (constCurvTensor k) e =
      (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 1) * k := by
  have hn : (Module.finrank ℝ V : ℝ) = Fintype.card ι := by
    rw [Module.finrank_eq_card_basis e.toBasis]
  simp only [scalarTrace, ricciTrace_constCurvTensor, real_inner_self_eq_norm_sq,
    e.orthonormal.1, one_pow, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
  ring

/-- The curvature operator of constant curvature `k`, `R(x, y) z = k (⟨y, z⟩ x − ⟨x, z⟩ y)`,
in the convention `R(X, Y) = [∇_X, ∇_Y] − ∇_[X,Y]`. Its pairing with `w` is `R_k(x, y, z, w)`
(`inner_constCurvOperator`). For `k = 1` this is the tensor `R₀` of the Schur page. -/
def constCurvOperator (k : ℝ) (x y z : V) : V := k • (⟪y, z⟫ • x - ⟪x, z⟫ • y)

/-- `⟨R(x, y) z, w⟩ = R_k(x, y, z, w)`: the operator and the four-tensor carry the same sign. -/
theorem inner_constCurvOperator (k : ℝ) (x y z w : V) :
    ⟪constCurvOperator k x y z, w⟫ = constCurvTensor k x y z w := by
  simp only [constCurvOperator, constCurvTensor, real_inner_smul_left, inner_sub_left]
  ring

/-- The cyclic sum in Schur's argument. For an orthonormal triple `(W, U, X)` and a linear form
`λ`, `λ(W) R₀(U, X) X + λ(U) R₀(X, W) X + λ(X) R₀(W, U) X = λ(W) U − λ(U) W`, since
`R₀(U, X) X = U`, `R₀(X, W) X = −W` and `R₀(W, U) X = 0`. Orthonormality is used in each of
these three evaluations. -/
theorem schur_cyclic_sum {W U X : V} (h : Orthonormal ℝ ![W, U, X]) (l : V →L[ℝ] ℝ) :
    l W • constCurvOperator 1 U X X + l U • constCurvOperator 1 X W X +
        l X • constCurvOperator 1 W U X = l W • U - l U • W := by
  have hXn : ‖X‖ = 1 := by simpa using h.1 2
  have hX : ⟪X, X⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hXn, one_pow]
  have hUX : ⟪U, X⟫ = 0 := by simpa using h.2 (i := 1) (j := 2) (by decide)
  have hWX : ⟪W, X⟫ = 0 := by simpa using h.2 (i := 0) (j := 2) (by decide)
  simp only [constCurvOperator, hX, hUX, hWX, one_smul, zero_smul, sub_zero, zero_sub,
    smul_zero, add_zero, smul_neg]
  abel

/-- **Schur's theorem, pointwise algebraic core** (the one use of dimension at least three).
Let `dim V ≥ 3` and let `λ` be a linear form on `V` (in the application, `λ = dk`). Suppose the
second Bianchi identity for `∇R = λ ⊗ R₀` holds on orthonormal triples:
`λ(W) R₀(U, X) X + λ(U) R₀(X, W) X + λ(X) R₀(W, U) X = 0`. Then `λ = 0`.
Proof: by `schur_cyclic_sum` the left side is `λ(W) U − λ(U) W`; pairing with `W` gives
`λ(U) = 0`. Dimension `≥ 3` lets every vector `U = eᵢ` of an orthonormal basis sit in an
orthonormal triple. In dimension two there is no orthonormal triple and the conclusion fails. -/
theorem schur_pointwise [FiniteDimensional ℝ V] (hn : 3 ≤ Module.finrank ℝ V) (l : V →L[ℝ] ℝ)
    (h : ∀ W U X : V, Orthonormal ℝ ![W, U, X] →
      l W • constCurvOperator 1 U X X + l U • constCurvOperator 1 X W X +
        l X • constCurvOperator 1 W U X = 0) :
    l = 0 := by
  set b := stdOrthonormalBasis ℝ V
  have key : ∀ i, l (b i) = 0 := by
    intro i
    have hcard : 1 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hj, m, hm, hjm⟩ := Finset.one_lt_card.mp hcard
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hmi : m ≠ i := Finset.ne_of_mem_erase hm
    have hinj : Function.Injective ![j, i, m] := by
      intro a c hac
      fin_cases a <;> fin_cases c <;> simp_all [eq_comm]
    have ho : Orthonormal ℝ ![b j, b i, b m] := by
      have := b.orthonormal.comp _ hinj
      convert this using 1
      funext a; fin_cases a <;> rfl
    have h0 := h _ _ _ ho
    rw [schur_cyclic_sum ho] at h0
    have h1 := congrArg (fun v => ⟪v, b j⟫) h0
    have hij : ⟪b i, b j⟫ = 0 := b.orthonormal.2 hji.symm
    have hjj : ⟪b j, b j⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    simp only [inner_sub_left, real_inner_smul_left, hij, hjj, inner_zero_left] at h1
    linarith
  exact ContinuousLinearMap.coe_injective (b.toBasis.ext (fun i => by simpa using key i))

end RicciFlow.Geometry.ConstantCurvature
