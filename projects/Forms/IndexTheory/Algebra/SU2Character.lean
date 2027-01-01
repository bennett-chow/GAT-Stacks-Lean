import IndexTheory.Algebra.HarmonicPolynomials
import IndexTheory.Topology.SphericalCotangentDefect
import Mathlib.Tactic.Module
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# The `SU(2)` character on harmonic polynomials

For a unit quaternion `u`, the trace of `P ↦ P(x · ū)` on the real harmonic homogeneous polynomials
of degree `j` on `ℝ⁴ = ℍ` is `(j + 1) U_j(Re u)` (`trace_harm_rightConj`), i.e.
`(j + 1) sin((j + 1)θ) / sin θ` for `Re u = cos θ`.

The proof computes the trace of a linear substitution on homogeneous polynomials in the monomial
basis, transfers it to complex coefficients, conjugates `x ↦ x ū` to `x ↦ x (Re u - |Im u| i)`,
diagonalizes this in complex coordinates, reads the trace off a product of geometric series, and
uses the Fischer splitting `tr(H_{j+2}) = tr(P_{j+2}) - tr(P_j)` of
`IndexTheory.Algebra.HarmonicPolynomials`. In degrees `0` and `1` all homogeneous polynomials are
harmonic (`HarmonicFrame.harmonic_eq_of_lt_two`).
-/

universe u v

noncomputable section


/-! ## Characters of `SU(2)` on homogeneous and harmonic polynomials on `ℍ = ℝ⁴` -/

namespace IndexTheory

namespace SU2Character

open MvPolynomial Finset

section Subst

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

/-- The linear substitution `(polySubst M P)(x) = P(M x)` over a field `K`. -/
def polySubst (M : Matrix σ σ K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => ∑ k, M i k • X k

theorem polySubst_X (M : Matrix σ σ K) (i : σ) : polySubst M (X i) = ∑ k, M i k • X k :=
  aeval_X _ _

theorem polySubst_polySubst (M N : Matrix σ σ K) (P : MvPolynomial σ K) :
    polySubst M (polySubst N P) = polySubst (N * M) P := by
  rw [polySubst, polySubst, polySubst, comp_aeval_apply]
  congr 2
  funext i
  simp only [map_sum, map_smul, aeval_X, Matrix.mul_apply, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  exact Finset.sum_comm

theorem polySubst_one [DecidableEq σ] (P : MvPolynomial σ K) : polySubst 1 P = P := by
  have h : (fun i => ∑ k, (1 : Matrix σ σ K) i k • (X k : MvPolynomial σ K)) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [polySubst, h, aeval_X_left_apply]

theorem polySubst_isHomogeneous (M : Matrix σ σ K) {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) : (polySubst M P).IsHomogeneous d := by
  have h := hP.aeval (fun i => ∑ k, M i k • (X k : MvPolynomial σ K))
    (fun i => IsHomogeneous.sum _ _ _ fun k _ => by
      rw [smul_eq_C_mul]
      exact (isHomogeneous_X K k).C_mul _)
  rw [one_mul] at h
  exact h

/-- `P ↦ P ∘ M` on the homogeneous polynomials of degree `j`. -/
def polySubstHom (M : Matrix σ σ K) (j : ℕ) : Module.End K (homogeneousSubmodule σ K j) :=
  (polySubst M).toLinearMap.restrict fun _ hP => polySubst_isHomogeneous M hP

theorem polySubstHom_apply (M : Matrix σ σ K) (j : ℕ) (P : homogeneousSubmodule σ K j) :
    (polySubstHom M j P : MvPolynomial σ K) = polySubst M P := rfl

/-- Similar substitutions have the same trace on homogeneous polynomials. -/
theorem trace_polySubstHom_conj [DecidableEq σ] (Q Qi D : Matrix σ σ K) (h : Q * Qi = 1) (j : ℕ) :
    LinearMap.trace K _ (polySubstHom (Qi * D * Q) j) =
      LinearMap.trace K _ (polySubstHom D j) := by
  have e : polySubstHom (Qi * D * Q) j =
      polySubstHom Q j * (polySubstHom D j * polySubstHom Qi j) := by
    ext P : 2
    simp only [Module.End.mul_apply, polySubstHom_apply, polySubst_polySubst, Matrix.mul_assoc]
  have e2 : polySubstHom D j * polySubstHom Qi j * polySubstHom Q j = polySubstHom D j := by
    ext P : 2
    simp only [Module.End.mul_apply, polySubstHom_apply, polySubst_polySubst, h,
      polySubst_one]
  rw [e, LinearMap.trace_mul_comm, e2]

end Subst

section Basis

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] [DecidableEq σ]

theorem mem_finsuppAntidiag_univ_iff (j : ℕ) (d : σ →₀ ℕ) :
    d ∈ finsuppAntidiag (univ : Finset σ) j ↔ d.degree = j := by
  rw [mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

theorem linIndep_monomial_antidiag (j : ℕ) :
    LinearIndependent K (fun d : finsuppAntidiag (univ : Finset σ) j =>
      (monomial (d : σ →₀ ℕ) (1 : K) : MvPolynomial σ K)) := by
  have h := (basisMonomials σ K).linearIndependent.comp
    (fun d : finsuppAntidiag (univ : Finset σ) j => (d : σ →₀ ℕ)) Subtype.val_injective
  convert h using 1
  funext d
  simp [coe_basisMonomials]

theorem span_monomial_antidiag (j : ℕ) :
    Submodule.span K (Set.range fun d : finsuppAntidiag (univ : Finset σ) j =>
      (monomial (d : σ →₀ ℕ) (1 : K) : MvPolynomial σ K)) = homogeneousSubmodule σ K j := by
  have hr : (Set.range fun d : finsuppAntidiag (univ : Finset σ) j =>
      (monomial (d : σ →₀ ℕ) (1 : K) : MvPolynomial σ K)) =
      (fun m => monomial m (1 : K)) '' {d : σ →₀ ℕ | d.degree = j} := by
    ext P
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, (mem_finsuppAntidiag_univ_iff j a).mp ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, (mem_finsuppAntidiag_univ_iff j a).mpr ha⟩, rfl⟩
  rw [hr, homogeneousSubmodule_eq_finsupp_supported]
  exact (restrictSupport_eq_span (R := K) _).symm

/-- The monomial basis of the homogeneous polynomials of degree `j`. -/
def homBasis (j : ℕ) :
    Module.Basis (finsuppAntidiag (univ : Finset σ) j) K (homogeneousSubmodule σ K j) :=
  (Module.Basis.span (linIndep_monomial_antidiag (K := K) j)).map
    (LinearEquiv.ofEq _ _ (span_monomial_antidiag j))

theorem homBasis_apply (j : ℕ) (d : finsuppAntidiag (univ : Finset σ) j) :
    (homBasis (K := K) j d : MvPolynomial σ K) = monomial (d : σ →₀ ℕ) 1 := by
  simp [homBasis, Module.Basis.span_apply]

theorem homBasis_repr (j : ℕ) (P : homogeneousSubmodule σ K j)
    (d : finsuppAntidiag (univ : Finset σ) j) :
    (homBasis j).repr P d = (P : MvPolynomial σ K).coeff (d : σ →₀ ℕ) := by
  classical
  conv_rhs => rw [← (homBasis j).sum_repr P]
  rw [Submodule.coe_sum, coeff_sum]
  simp only [Submodule.coe_smul, coeff_smul, homBasis_apply, coeff_monomial, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ he
    split_ifs with h
    · exact absurd (Subtype.ext h) he
    · rfl
  · simp

/-- **Trace on homogeneous polynomials in the monomial basis.** -/
theorem trace_restrict_eq_sum_coeff (j : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
    (hf : ∀ P ∈ homogeneousSubmodule σ K j, f P ∈ homogeneousSubmodule σ K j) :
    LinearMap.trace K _ (f.restrict hf) =
      ∑ d ∈ finsuppAntidiag (univ : Finset σ) j, (f (monomial d 1)).coeff d := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (homBasis j), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, homBasis_repr, LinearMap.coe_restrict_apply,
    homBasis_apply]
  exact Finset.sum_coe_sort (finsuppAntidiag (univ : Finset σ) j)
    (fun d => (f (monomial d 1)).coeff d)

theorem trace_polySubstHom (M : Matrix σ σ K) (j : ℕ) :
    LinearMap.trace K _ (polySubstHom M j) =
      ∑ d ∈ finsuppAntidiag (univ : Finset σ) j, (polySubst M (monomial d 1)).coeff d :=
  trace_restrict_eq_sum_coeff j (polySubst M).toLinearMap _

/-- A diagonal substitution scales each monomial. -/
theorem polySubst_diagonal_monomial (c : σ → K) (d : σ →₀ ℕ) :
    polySubst (Matrix.diagonal c) (monomial d 1) = C (∏ i, c i ^ d i) * monomial d 1 := by
  have hX : ∀ i, polySubst (Matrix.diagonal c) (X i) = C (c i) * X i := by
    intro i
    rw [polySubst_X]
    simp [Matrix.diagonal_apply, smul_eq_C_mul]
  rw [← prod_X_pow_eq_monomial, map_prod]
  have hx : ∀ x ∈ d.support, polySubst (Matrix.diagonal c) (X x ^ d x) =
      C (c x ^ d x) * X x ^ d x := by
    intro x _
    rw [map_pow, hX, mul_pow, ← map_pow]
  rw [Finset.prod_congr rfl hx, Finset.prod_mul_distrib, ← map_prod]
  congr 2
  exact Finsupp.prod_fintype d (fun i k => c i ^ k) (fun i => pow_zero _)

theorem trace_polySubstHom_diagonal (c : σ → K) (j : ℕ) :
    LinearMap.trace K _ (polySubstHom (Matrix.diagonal c) j) =
      ∑ d ∈ finsuppAntidiag (univ : Finset σ) j, ∏ i, c i ^ d i := by
  rw [trace_polySubstHom]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [polySubst_diagonal_monomial, coeff_C_mul]
  simp

/-- The trace of a diagonal substitution as a coefficient of a product of geometric series. -/
theorem trace_diagonal_eq_coeff (c : σ → K) (j : ℕ) :
    LinearMap.trace K _ (polySubstHom (Matrix.diagonal c) j) =
      PowerSeries.coeff j (∏ i, PowerSeries.mk fun k => c i ^ k) := by
  rw [trace_polySubstHom_diagonal, PowerSeries.coeff_prod]
  simp only [PowerSeries.coeff_mk]

end Basis

section RealComplex

variable {σ : Type v} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
theorem polySubst_map_ofReal (A : Matrix σ σ ℝ) (P : MvPolynomial σ ℝ) :
    polySubst (A.map (algebraMap ℝ ℂ)) (map (algebraMap ℝ ℂ) P) =
      map (algebraMap ℝ ℂ) (polySubst A P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, polySubst, polySubst, aeval_C, aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, map_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_X, polySubst_X, map_mul (polySubst A), polySubst_X, map_mul,
      map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, map_X, Matrix.map_apply]

/-- **Real and complex traces agree.** -/
theorem trace_polySubstHom_ofReal (A : Matrix σ σ ℝ) (j : ℕ) :
    ((LinearMap.trace ℝ _ (polySubstHom A j) : ℝ) : ℂ) =
      LinearMap.trace ℂ _ (polySubstHom (A.map (algebraMap ℝ ℂ)) j) := by
  rw [trace_polySubstHom, trace_polySubstHom, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : (monomial d (1 : ℂ) : MvPolynomial σ ℂ) = map (algebraMap ℝ ℂ) (monomial d 1) := by
    rw [map_monomial, RingHom.map_one]
  rw [h1, polySubst_map_ofReal, coeff_map]
  rfl

end RealComplex

end SU2Character

end IndexTheory

namespace IndexTheory

namespace SU2Character

open MvPolynomial Finset

section Sums

variable {R : Type u} [CommRing R]

/-- The geometric power series `Σ_k z^k X^k`. -/
def geomSeries (z : R) : PowerSeries R := PowerSeries.mk fun k => z ^ k

theorem coeff_geomSeries_mul_self (z : R) (n : ℕ) :
    PowerSeries.coeff n (geomSeries z * geomSeries z) = ((n : R) + 1) * z ^ n := by
  rw [PowerSeries.coeff_mul]
  have h : ∀ p ∈ antidiagonal n,
      PowerSeries.coeff p.1 (geomSeries z) * PowerSeries.coeff p.2 (geomSeries z) = z ^ n := by
    intro p hp
    rw [geomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← pow_add,
      mem_antidiagonal.mp hp]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

/-- `T(j) = Σ_{p+q=j} (p+1)(q+1) w^p z^q`, the character of `Sym^j` of `diag(w, w, z, z)`. -/
def bigradedSum (w z : R) (j : ℕ) : R :=
  ∑ p ∈ antidiagonal j, ((p.1 : R) + 1) * w ^ p.1 * (((p.2 : R) + 1) * z ^ p.2)

/-- `S(m) = Σ_{p+q=m} w^p z^q`. -/
def pairSum (w z : R) (m : ℕ) : R := ∑ p ∈ antidiagonal m, w ^ p.1 * z ^ p.2

theorem coeff_geomSeries_four (w z : R) (j : ℕ) :
    PowerSeries.coeff j ((geomSeries w * geomSeries w) * (geomSeries z * geomSeries z)) =
      bigradedSum w z j := by
  rw [PowerSeries.coeff_mul, bigradedSum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_geomSeries_mul_self, coeff_geomSeries_mul_self]

theorem pairSum_succ (w z : R) (m : ℕ) : pairSum w z (m + 1) = w ^ (m + 1) + z * pairSum w z m := by
  rw [pairSum, Finset.Nat.sum_antidiagonal_succ', pairSum, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun p _ => ?_
    ring

theorem pairSum_add_two (w z : R) (hwz : w * z = 1) (m : ℕ) :
    pairSum w z (m + 2) = (w + z) * pairSum w z (m + 1) - pairSum w z m := by
  have h1 := pairSum_succ w z (m + 1)
  have h2 := pairSum_succ w z m
  rw [h1, h2]
  linear_combination (-pairSum w z m) * hwz

/-- **Two-step recursion.** `T(n + 2) = (n + 3) S(n + 2) + T(n)` when `w z = 1`. -/
theorem bigradedSum_add_two (w z : R) (hwz : w * z = 1) (n : ℕ) :
    bigradedSum w z (n + 2) = ((n : R) + 3) * pairSum w z (n + 2) + bigradedSum w z n := by
  have hpt : ∀ p ∈ antidiagonal (n + 2),
      ((p.1 : R) + 1) * w ^ p.1 * (((p.2 : R) + 1) * z ^ p.2) =
        ((n : R) + 3) * (w ^ p.1 * z ^ p.2) + ((p.1 : R) * p.2) * (w ^ p.1 * z ^ p.2) := by
    intro p hp
    have hs : ((p.1 + p.2 : ℕ) : R) = ((n + 2 : ℕ) : R) := by rw [mem_antidiagonal.mp hp]
    push_cast at hs
    linear_combination (w ^ p.1 * z ^ p.2) * hs
  rw [bigradedSum, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, pairSum]
  congr 1
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', bigradedSum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast
  linear_combination (((p.1 : R) + 1) * ((p.2 : R) + 1) * w ^ p.1 * z ^ p.2) * hwz

/-- `S(m)` is the Chebyshev polynomial `U_m` at `(w + z)/2`. -/
theorem pairSum_eq_chebyshev (w z : R) (hwz : w * z = 1) (a : ℝ) (f : ℝ →+* R)
    (ha : w + z = f (2 * a)) (m : ℕ) :
    pairSum w z m = f ((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval a) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [pairSum, Polynomial.Chebyshev.U_zero]
    | 1, _ =>
      have : pairSum w z 1 = w + z := by
        rw [pairSum_succ]
        simp [pairSum]
      rw [this, ha]
      simp [Polynomial.Chebyshev.U_one]
    | m + 2, ih =>
      rw [pairSum_add_two w z hwz, ih (m + 1) (by omega), ih m (by omega), ha, ← map_mul,
        ← map_sub]
      congr 1
      have hU := Polynomial.Chebyshev.U_add_two ℝ (m : ℤ)
      push_cast
      rw [hU]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]

end Sums

section Quaternion

open Quaternion SphericalCotangentDefect

/-- The matrix of `x ↦ x * star q` is multiplicative in `q`. -/
theorem rightConjMulMatrix_mul (p q : ℍ) :
    rightConjMulMatrix (p * q) = rightConjMulMatrix p * rightConjMulMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightConjMulMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem rightConjMulMatrix_one : rightConjMulMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rightConjMulMatrix]

/-- For a unit quaternion, the matrix of `x ↦ x * star u` is orthogonal. -/
theorem rightConjMulMatrix_transpose_mul {u : ℍ} (hu : normSq u = 1) :
    (rightConjMulMatrix u).transpose * rightConjMulMatrix u = 1 := by
  rw [normSq_def'] at hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightConjMulMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | linear_combination hu | ring

/-- The norm of the imaginary part of a quaternion. -/
def imNorm (u : ℍ) : ℝ := Real.sqrt (u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2)

/-- **Normal form of a quaternion.** Every quaternion `u` is conjugate, by a nonzero
quaternion `v`, to `Re u + |Im u| i`. -/
theorem exists_mul_eq_mul_normal (u : ℍ) :
    ∃ v : ℍ, v ≠ 0 ∧ v * u = (⟨u.re, imNorm u, 0, 0⟩ : ℍ) * v := by
  set b := imNorm u with hb
  have hb2 : b ^ 2 = u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 :=
    Real.sq_sqrt (by positivity)
  by_cases h : u.imI = -b ∧ u.imJ = 0 ∧ u.imK = 0
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨⟨0, 0, 1, 0⟩, fun h0 => by simpa using congrArg (fun q : ℍ => q.imJ) h0, ?_⟩
    ext <;> simp [h1, h2, h3]
  · refine ⟨⟨b + u.imI, 0, u.imK, -u.imJ⟩, fun h0 => h ?_, ?_⟩
    · have e1 := congrArg (fun q : ℍ => q.re) h0
      have e3 := congrArg (fun q : ℍ => q.imJ) h0
      have e4 := congrArg (fun q : ℍ => q.imK) h0
      change b + u.imI = 0 at e1
      change u.imK = 0 at e3
      change -u.imJ = 0 at e4
      refine ⟨by linarith, by linarith, by linarith⟩
    · ext <;> simp <;> first | linear_combination hb2 | linear_combination -hb2 | ring

end Quaternion

end SU2Character

end IndexTheory

/-! ## Harmonic polynomials of degree `0` and `1` -/

namespace IndexTheory

namespace HarmonicFrame

open MvPolynomial

theorem pderiv_eq_zero_of_hom_zero {P : MvPolynomial (Fin 4) ℝ}
    (h : P.IsHomogeneous 0) (i : Fin 4) : pderiv i P = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

/-- In degrees `0` and `1` every homogeneous polynomial is harmonic. -/
theorem harmonic_eq_of_lt_two {j : ℕ} (hj : j < 2) :
    Fischer.harmonic (σ := Fin 4) j = homogeneousSubmodule (Fin 4) ℝ j := by
  refine le_antisymm inf_le_left fun P hP => ⟨hP, ?_⟩
  change Fischer.laplacian P = 0
  rw [Fischer.laplacian_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := (hP : P.IsHomogeneous j).pderiv (i := i)
  have h0 : j - 1 = 0 := by omega
  rw [h0] at h1
  exact pderiv_eq_zero_of_hom_zero h1 i

end HarmonicFrame

end IndexTheory

namespace IndexTheory

namespace SU2Character

open MvPolynomial Finset

section Character

open Quaternion SphericalCotangentDefect

/-- The complex coordinates `(x₀ - i x₁, x₂ + i x₃, x₀ + i x₁, x₂ - i x₃)` diagonalizing the right
multiplications by `a + b i`. -/
def diagCoord : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, -Complex.I, 0, 0; 0, 0, 1, Complex.I; 1, Complex.I, 0, 0; 0, 0, 1, -Complex.I]

/-- The inverse change of coordinates. -/
def diagCoordInv : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1 / 2, 0, 1 / 2, 0; Complex.I / 2, 0, -Complex.I / 2, 0; 0, 1 / 2, 0, 1 / 2;
    0, -Complex.I / 2, 0, Complex.I / 2]

theorem diagCoord_mul_diagCoordInv : diagCoord * diagCoordInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagCoord, diagCoordInv, Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff] <;>
    norm_num

/-- `x ↦ x (a - b i)` is diagonal, with eigenvalues `w, w, w̄, w̄` (`w = a + b i`), in the
coordinates `diagCoord`. -/
theorem rightConjMulMatrix_map_normal (a b : ℝ) :
    (rightConjMulMatrix ⟨a, b, 0, 0⟩).map (algebraMap ℝ ℂ) =
      diagCoordInv * Matrix.diagonal ![⟨a, b⟩, ⟨a, b⟩, ⟨a, -b⟩, ⟨a, -b⟩] * diagCoord := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [diagCoord, diagCoordInv, rightConjMulMatrix] <;>
    ring

theorem prod_geom_four (w z : ℂ) :
    ∏ i : Fin 4, PowerSeries.mk (fun k => (![w, w, z, z] i) ^ k) =
      (geomSeries w * geomSeries w) * (geomSeries z * geomSeries z) := by
  rw [Fin.prod_univ_four]
  simp [geomSeries, mul_assoc]

/-- The trace of `x ↦ x (a - b i)` on homogeneous polynomials of degree `j`. -/
theorem trace_polySubstHom_normal (a b : ℝ) (j : ℕ) :
    ((LinearMap.trace ℝ _ (polySubstHom (rightConjMulMatrix ⟨a, b, 0, 0⟩) j) : ℝ) : ℂ) =
      bigradedSum (⟨a, b⟩ : ℂ) ⟨a, -b⟩ j := by
  rw [trace_polySubstHom_ofReal, rightConjMulMatrix_map_normal,
    trace_polySubstHom_conj _ _ _ diagCoord_mul_diagCoordInv,
    trace_diagonal_eq_coeff, prod_geom_four, coeff_geomSeries_four]

theorem imNorm_sq (u : ℍ) : imNorm u ^ 2 = u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **The character of `Sym^j(ℝ⁴)` under `x ↦ x * star u`**, for any quaternion `u`. -/
theorem trace_hom_rightConj (u : ℍ) (j : ℕ) :
    ((LinearMap.trace ℝ _ (polySubstHom (rightConjMulMatrix u) j) : ℝ) : ℂ) =
      bigradedSum (⟨u.re, imNorm u⟩ : ℂ) ⟨u.re, -imNorm u⟩ j := by
  obtain ⟨v, hv, hvu⟩ := exists_mul_eq_mul_normal u
  have hM : rightConjMulMatrix u = rightConjMulMatrix v⁻¹ *
      rightConjMulMatrix ⟨u.re, imNorm u, 0, 0⟩ * rightConjMulMatrix v := by
    rw [← rightConjMulMatrix_mul, ← rightConjMulMatrix_mul, mul_assoc, ← hvu, ← mul_assoc,
      inv_mul_cancel₀ hv, one_mul]
  have hinv : rightConjMulMatrix v * rightConjMulMatrix v⁻¹ = 1 := by
    rw [← rightConjMulMatrix_mul, mul_inv_cancel₀ hv, rightConjMulMatrix_one]
  rw [hM, trace_polySubstHom_conj _ _ _ hinv, trace_polySubstHom_normal]

private theorem trace_eq_of_intertwine {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (e : M ≃ₗ[ℝ] N) (f : Module.End ℝ M) (g : Module.End ℝ N)
    (h : ∀ m, g (e m) = e (f m)) : LinearMap.trace ℝ N g = LinearMap.trace ℝ M f := by
  have : g = e.conj f := by
    ext n
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
    rw [← h, LinearEquiv.apply_symm_apply]
  rw [this, LinearMap.trace_conj']

theorem substHom_eq_polySubstHom (A : Matrix (Fin 4) (Fin 4) ℝ) (j : ℕ) :
    Fischer.substHom A j = polySubstHom A j := rfl

theorem trace_substHarm_of_lt_two (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.transpose * A = 1)
    {j : ℕ} (hj : j < 2) :
    LinearMap.trace ℝ _ (Fischer.substHarm A hA j) = LinearMap.trace ℝ _ (polySubstHom A j) := by
  refine (trace_eq_of_intertwine
    (LinearEquiv.ofEq _ _ (HarmonicFrame.harmonic_eq_of_lt_two hj)) _ _ fun P => ?_).symm
  apply Subtype.ext
  rfl

/-- **The `SU(2)` character on harmonic polynomials.** For a unit quaternion `u`, the trace of
`P ↦ P(x * star u)` on the harmonic homogeneous polynomials of degree `j` on `ℝ⁴ = ℍ` is
`(j + 1) U_j(Re u)`, i.e. `(j + 1) sin((j + 1)θ) / sin θ` for `Re u = cos θ`. -/
theorem trace_harm_rightConj {u : ℍ} (hu : normSq u = 1) (j : ℕ) :
    LinearMap.trace ℝ _
        (Fischer.substHarm (rightConjMulMatrix u) (rightConjMulMatrix_transpose_mul hu) j) =
      ((j : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ j).eval u.re := by
  set w : ℂ := ⟨u.re, imNorm u⟩ with hw
  set z : ℂ := ⟨u.re, -imNorm u⟩ with hz
  have hwz : w * z = 1 := by
    rw [normSq_def'] at hu
    apply Complex.ext
    · simp only [hw, hz, Complex.mul_re, Complex.one_re]
      linear_combination hu + imNorm_sq u
    · simp only [hw, hz, Complex.mul_im, Complex.one_im]
      ring
  have hsum : w + z = Complex.ofRealHom (2 * u.re) := by
    apply Complex.ext
    · simp only [hw, hz, Complex.add_re, Complex.ofRealHom_eq_coe, Complex.ofReal_re]
      ring
    · simp [hw, hz]
  have hS : ∀ m : ℕ, pairSum w z m =
      (((Polynomial.Chebyshev.U ℝ (m : ℤ)).eval u.re : ℝ) : ℂ) := fun m =>
    pairSum_eq_chebyshev w z hwz u.re Complex.ofRealHom hsum m
  apply Complex.ofReal_injective
  match j with
  | 0 =>
    rw [trace_substHarm_of_lt_two _ _ (by norm_num), trace_hom_rightConj]
    simp [bigradedSum, Polynomial.Chebyshev.U_zero]
  | 1 =>
    rw [trace_substHarm_of_lt_two _ _ (by norm_num), trace_hom_rightConj,
      ← hw, ← hz]
    have h1 : bigradedSum w z 1 = 2 * (w + z) := by
      simp [bigradedSum, Finset.Nat.antidiagonal_succ]
      ring
    rw [h1, hsum]
    simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Complex.ofRealHom_eq_coe]
    push_cast
    ring
  | n + 2 =>
    have hadd := Fischer.trace_substHom_add (rightConjMulMatrix u)
      (rightConjMulMatrix_transpose_mul hu) n
    rw [substHom_eq_polySubstHom, substHom_eq_polySubstHom] at hadd
    have hH : LinearMap.trace ℝ _
        (Fischer.substHarm (rightConjMulMatrix u) (rightConjMulMatrix_transpose_mul hu) (n + 2)) =
        LinearMap.trace ℝ _ (polySubstHom (rightConjMulMatrix u) (n + 2)) -
          LinearMap.trace ℝ _ (polySubstHom (rightConjMulMatrix u) n) := by
      linarith
    rw [hH, Complex.ofReal_sub, trace_hom_rightConj,
      trace_hom_rightConj, ← hw, ← hz, bigradedSum_add_two w z hwz, hS,
      Complex.ofReal_mul]
    push_cast
    ring

/-- The character in angle form: `tr(R_u | H_j) · sin θ = (j + 1) sin((j + 1)θ)` when
`Re u = cos θ`. -/
theorem trace_harm_rightConj_mul_sin {u : ℍ} (hu : normSq u = 1) (j : ℕ)
    {θ : ℝ} (hθ : u.re = Real.cos θ) :
    LinearMap.trace ℝ _
        (Fischer.substHarm (rightConjMulMatrix u) (rightConjMulMatrix_transpose_mul hu) j) *
        Real.sin θ = ((j : ℝ) + 1) * Real.sin (((j : ℝ) + 1) * θ) := by
  rw [trace_harm_rightConj hu, hθ, mul_assoc,
    Polynomial.Chebyshev.U_real_cos θ (j : ℤ)]
  push_cast
  ring

end Character

end SU2Character

end IndexTheory

end
