import Continuation.DiracHeat.Analysis.HilbertDiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Basic

/-!
# Basis-independent diagonal traces for positive summable multipliers

The diagonal sum is taken in an arbitrary complex Hilbert basis, not only the
basis used to construct the operator. Nonnegative summable coefficients give
absolute convergence and the same value in every basis. This is the analytic
trace comparison needed for spectral heat operators; no finite-dimensional
`LinearMap.trace` is applied to the ambient Hilbert space.
-/

noncomputable section

open scoped InnerProductSpace

namespace HilbertBasis

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The complex quadratic diagonal of a real multiplier is its weighted Parseval sum. -/
theorem hasSum_inner_boundedDiagonal (b : HilbertBasis ι ℂ H)
    (a : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖(a i : ℂ)‖ ≤ C) (x : H) :
    HasSum (fun i => ((a i * ‖b.repr x i‖ ^ 2 : ℝ) : ℂ))
      (inner ℂ x (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha x)) := by
  have hh := b.hasSum_inner_mul_inner x
    (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha x)
  have he (i : ι) : inner ℂ x (b i) *
      inner ℂ (b i) (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha x) =
      ((a i * ‖b.repr x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm (𝕜 := ℂ) x (b i), ← b.repr_apply_apply x i,
      ← b.repr_apply_apply (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha x) i,
      boundedDiagonal_repr]
    calc
      _ = (a i : ℂ) * (starRingEnd ℂ (b.repr x i) * b.repr x i) := by ring
      _ = _ := by rw [RCLike.conj_mul]; push_cast; rfl
  exact hh.congr_fun (fun i => (he i).symm)

/-- Taking the real part gives the real weighted Parseval sum. -/
theorem hasSum_re_inner_boundedDiagonal (b : HilbertBasis ι ℂ H)
    (a : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖(a i : ℂ)‖ ≤ C) (x : H) :
    HasSum (fun i => a i * ‖b.repr x i‖ ^ 2)
      (inner ℂ x (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha x)).re := by
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
    (b.hasSum_inner_boundedDiagonal a hC ha x).mapL Complex.reCLM

/-- The quadratic diagonal is real, proved from the same complex-linear operator. -/
theorem ofReal_re_inner_boundedDiagonal (b : HilbertBasis ι ℂ H)
    (a : ι → ℝ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖(a i : ℂ)‖ ≤ C) (x : H) :
    ((inner ℂ x (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha x)).re : ℂ) =
      inner ℂ x (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha x) :=
  ((b.hasSum_re_inner_boundedDiagonal a hC ha x).mapL Complex.ofRealCLM).unique
    (b.hasSum_inner_boundedDiagonal a hC ha x)

/-- Changing Hilbert bases preserves the sum of squared transition coefficients. -/
theorem hasSum_norm_sq_transition (b : HilbertBasis ι ℂ H) (e : HilbertBasis κ ℂ H)
    (i : ι) : HasSum (fun j => ‖b.repr (e j) i‖ ^ 2) 1 := by
  have he := e.hasSum_norm_sq_repr (b i)
  simpa only [b.repr_apply_apply, e.repr_apply_apply, norm_inner_symm (b i),
    b.orthonormal.norm_eq_one, one_pow] using he

/-- The real diagonal sum of a positive summable multiplier converges to its
coefficient sum in every complex Hilbert basis. -/
theorem hasSum_re_diagonal_boundedDiagonal (b : HilbertBasis ι ℂ H)
    (e : HilbertBasis κ ℂ H) (a : ι → ℝ) (hn : ∀ i, 0 ≤ a i)
    (hs : Summable a) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖(a i : ℂ)‖ ≤ C) :
    HasSum (fun j => (inner ℂ (e j)
      (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha (e j))).re) (∑' i, a i) := by
  let f : ι × κ → ℝ := fun p => a p.1 * ‖b.repr (e p.2) p.1‖ ^ 2
  have hrow (i : ι) : HasSum (fun j => f (i, j)) (a i) := by
    simpa only [f, mul_one] using (b.hasSum_norm_sq_transition e i).mul_left (a i)
  have hprod : Summable f := (summable_prod_of_nonneg
    (fun p => mul_nonneg (hn p.1) (sq_nonneg _))).mpr
      ⟨fun i => (hrow i).summable, hs.congr (fun i => (hrow i).tsum_eq.symm)⟩
  have hcol (j : κ) : (∑' i, f (i, j)) =
      (inner ℂ (e j) (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha (e j))).re :=
    (b.hasSum_re_inner_boundedDiagonal a hC ha (e j)).tsum_eq
  have htotal : (∑' j, ∑' i, f (i, j)) = ∑' i, a i := by
    exact (Summable.tsum_comm (f := fun i j => f (i, j)) hprod).trans
      (tsum_congr (fun i => (hrow i).tsum_eq))
  have hh := hprod.prod_symm.prod.hasSum
  change HasSum (fun j => ∑' i, f (i, j)) (∑' j, ∑' i, f (i, j)) at hh
  rw [htotal] at hh
  exact hh.congr_fun (fun j => (hcol j).symm)

/-- The actual complex diagonal sum in every Hilbert basis equals the same
summable nonnegative coefficient sum, with no realification factor. -/
theorem hasSum_diagonal_boundedDiagonal (b : HilbertBasis ι ℂ H)
    (e : HilbertBasis κ ℂ H) (a : ι → ℝ) (hn : ∀ i, 0 ≤ a i)
    (hs : Summable a) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ i, ‖(a i : ℂ)‖ ≤ C) :
    HasSum (fun j => inner ℂ (e j)
      (b.boundedDiagonal (fun i => (a i : ℂ)) hC ha (e j))) ((∑' i, a i : ℝ) : ℂ) := by
  simpa only [Complex.ofRealCLM_apply, ofReal_re_inner_boundedDiagonal] using
    (b.hasSum_re_diagonal_boundedDiagonal e a hn hs hC ha).mapL Complex.ofRealCLM

end HilbertBasis
