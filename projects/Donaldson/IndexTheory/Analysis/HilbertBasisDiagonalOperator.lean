import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Bounded operators diagonal in a real Hilbert basis -/
noncomputable section
open scoped RealInnerProductSpace

namespace HilbertBasis
variable {ι X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- A bounded operator with real diagonal coefficients in a Hilbert basis is self-adjoint. -/
theorem isSelfAdjoint_of_repr_apply (b : HilbertBasis ι ℝ X) (T : X →L[ℝ] X)
    (w : ι → ℝ) (hT : ∀ x i, b.repr (T x) i = w i * b.repr x i) :
    IsSelfAdjoint T := by
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro x y
  change inner ℝ (T x) y = inner ℝ x (T y)
  rw [← b.tsum_inner_mul_inner (T x) y, ← b.tsum_inner_mul_inner x (T y)]
  apply tsum_congr
  intro i
  rw [real_inner_comm (b i) (T x), real_inner_comm (b i) x]
  simp only [← b.repr_apply_apply, hT]
  ring

omit [CompleteSpace X] in
/-- Nonnegative real diagonal coefficients give a nonnegative quadratic form. -/
theorem inner_nonneg_of_repr_apply (b : HilbertBasis ι ℝ X) (T : X →L[ℝ] X)
    (w : ι → ℝ) (hT : ∀ x i, b.repr (T x) i = w i * b.repr x i)
    (hw : ∀ i, 0 ≤ w i) (x : X) : 0 ≤ inner ℝ x (T x) := by
  rw [← b.tsum_inner_mul_inner x (T x)]
  apply tsum_nonneg
  intro i
  rw [real_inner_comm (b i) x]
  simp only [← b.repr_apply_apply, hT]
  have h := mul_nonneg (hw i) (sq_nonneg (b.repr x i))
  nlinarith only [h]

omit [CompleteSpace X] in
/-- A bounded diagonal operator with no zero diagonal coefficient is injective. -/
theorem injective_of_repr_apply (b : HilbertBasis ι ℝ X) (T : X →L[ℝ] X)
    (w : ι → ℝ) (hT : ∀ x i, b.repr (T x) i = w i * b.repr x i)
    (hw : ∀ i, w i ≠ 0) : Function.Injective T := by
  intro x y h
  apply b.repr.injective
  ext i
  have he := congrArg (fun z => b.repr z i) h
  rw [hT, hT] at he
  exact mul_left_cancel₀ (hw i) he


omit [CompleteSpace X] in
/-- A symmetric operator acts diagonally on coefficients in a Hilbert eigenbasis. -/
theorem repr_apply_of_isSymmetric (b : HilbertBasis ι ℝ X) (T : X →L[ℝ] X)
    (hT : T.toLinearMap.IsSymmetric) (w : ι → ℝ)
    (hb : ∀ i, T (b i) = w i • b i) (x : X) (i : ι) :
    b.repr (T x) i = w i * b.repr x i := by
  calc
    b.repr (T x) i = inner ℝ (b i) (T x) := b.repr_apply_apply (T x) i
    _ = inner ℝ (T (b i)) x := (hT (b i) x).symm
    _ = w i * b.repr x i := by
      rw [hb, real_inner_smul_left, b.repr_apply_apply]

omit [CompleteSpace X] in
/-- Bounded operators diagonal in the same real Hilbert basis commute. -/
theorem commute_of_repr_apply (b : HilbertBasis ι ℝ X) (T S : X →L[ℝ] X)
    (v w : ι → ℝ) (hT : ∀ x i, b.repr (T x) i = v i * b.repr x i)
    (hS : ∀ x i, b.repr (S x) i = w i * b.repr x i) : Commute T S := by
  apply ContinuousLinearMap.ext
  intro x
  apply b.repr.injective
  ext i
  change b.repr (T (S x)) i = b.repr (S (T x)) i
  rw [hT, hS, hS, hT]
  ring


omit [CompleteSpace X] in
/-- A function of diagonal coefficients preserves an eigenvector with the transformed eigenvalue. -/
theorem apply_eigenvector_of_repr_apply (b : HilbertBasis ι ℝ X) (T S : X →L[ℝ] X)
    (v : ι → ℝ) (F : ℝ → ℝ)
    (hT : ∀ x i, b.repr (T x) i = v i * b.repr x i)
    (hS : ∀ x i, b.repr (S x) i = F (v i) * b.repr x i)
    {μ : ℝ} (x : X) (hx : T x = μ • x) : S x = F μ • x := by
  apply b.repr.injective
  ext i
  simp only [hS, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : v i = μ
  · rw [hi]
  · have h := congrArg (fun y => b.repr y i) hx
    rw [hT] at h
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h
    have hz : b.repr x i = 0 := (mul_eq_mul_right_iff.mp h).resolve_left hi
    rw [hz, mul_zero, mul_zero]

end HilbertBasis
