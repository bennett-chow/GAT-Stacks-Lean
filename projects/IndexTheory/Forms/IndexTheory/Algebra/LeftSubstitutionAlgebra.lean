import IndexTheory.Algebra.TwoSidedCharacter
import IndexTheory.Algebra.HarmonicFrame

/-!
# The span of the left multiplications on harmonic polynomials

For `c ∈ ℍ`, `x ↦ c x` is a similarity of `ℝ⁴`, so the substitution `L_c : P ↦ P(c x)` preserves the
harmonic homogeneous polynomials `H_j` (`leftSubst`). The linear span of all `L_c` in `End(H_j)`
is a subalgebra (`leftAlg`) which contains the quaternionic frame operators `X_r`
(`frameOp_mem_leftAlg`): `X_r` is the coefficient of `t` in the polynomial curve
`t ↦ L_{1 + t e_r}`. Every `A ∈ leftAlg` factorizes against the right substitutions
`R_b : P ↦ P(x b̄)`: `(j + 1) tr(A ∘ R_b) = tr(A) U_j(Re b)` (`trace_mul_rightSubst`).
-/

noncomputable section

universe u

namespace IndexTheory

namespace TwoSidedChar

open MvPolynomial SphericalCotangentDefect SU2Character HarmonicFrame
open scoped Quaternion

/-! ### Polynomial curves in vector spaces -/

/-- A polynomial curve in a real vector space that vanishes identically has zero coefficients. -/
theorem coeff_eq_zero_of_forall {V : Type u} [AddCommGroup V] [Module ℝ V] (n : ℕ)
    (Q : ℕ → V) (h : ∀ t : ℝ, ∑ k ∈ Finset.range n, t ^ k • Q k = 0) :
    ∀ k < n, Q k = 0 := by
  intro k hk
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  let p : Polynomial ℝ := ∑ i ∈ Finset.range n, Polynomial.C (φ (Q i)) * Polynomial.X ^ i
  have hp : p = 0 := by
    apply Polynomial.funext
    intro t
    have := congrArg φ (h t)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hc := congrArg (fun q => Polynomial.coeff q k) hp
  simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single k (fun i _ hik => ite_eq_right (Ne.symm hik))
    (fun hkn => absurd (Finset.mem_range.mpr hk) hkn), ite_eq_left rfl] at hc
  exact hc

/-! ### Scaling and the left substitutions -/

/-- Homogeneous polynomials scale: `P(r x) = r^j P(x)`. -/
theorem linSubst_smul_one {P : MvPolynomial (Fin 4) ℝ} {j : ℕ} (hP : P.IsHomogeneous j) (r : ℝ) :
    Fischer.linSubst (r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) P = r ^ j • P := by
  have hf : (fun i => ∑ k, (r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) i k • (X k : MvPolynomial (Fin 4) ℝ))
      = fun i => C r * X i := by
    funext i
    simp [Matrix.smul_apply, Matrix.one_apply, smul_eq_C_mul]
  have hP' : P = aeval X P := (aeval_X_left_apply P).symm
  rw [Fischer.linSubst, hf]
  conv_rhs => rw [hP']
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = j := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    have h' : d.degree = j := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    rw [← Finsupp.degree_eq_sum]
    exact h'
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, smul_eq_C_mul,
    map_pow]
  ring

theorem leftMulMatrix_smul (r : ℝ) (q : ℍ) : leftMulMatrix (r • q) = r • leftMulMatrix q := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [leftMulMatrix]

theorem leftMulMatrix_add (p q : ℍ) : leftMulMatrix (p + q) = leftMulMatrix p + leftMulMatrix q := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [leftMulMatrix] <;> ring

/-- Every quaternion is a real multiple of a unit quaternion. -/
theorem exists_smul_unit (c : ℍ) : ∃ (r : ℝ) (u : ℍ), Quaternion.normSq u = 1 ∧ c = r • u := by
  by_cases hc : c = 0
  · exact ⟨0, 1, by simp, by simp [hc]⟩
  · have hn : 0 < Quaternion.normSq c :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_eq_zero.not.mpr hc))
    set r := Real.sqrt (Quaternion.normSq c) with hr
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    refine ⟨r, r⁻¹ • c, ?_, ?_⟩
    · rw [Quaternion.normSq_smul, inv_pow, hr, Real.sq_sqrt hn.le, inv_mul_cancel₀ hn.ne']
    · rw [smul_smul, mul_inv_cancel₀ hr0, one_smul]

theorem linSubst_leftMul_smul {P : MvPolynomial (Fin 4) ℝ} {j : ℕ} (hP : P.IsHomogeneous j)
    (r : ℝ) (u : ℍ) :
    Fischer.linSubst (leftMulMatrix (r • u)) P = r ^ j • Fischer.linSubst (leftMulMatrix u) P := by
  rw [leftMulMatrix_smul, ← smul_one_mul, ← Fischer.linSubst_linSubst, linSubst_smul_one hP,
    map_smul]

theorem linSubst_leftMul_mem {c : ℍ} {j : ℕ} {P : MvPolynomial (Fin 4) ℝ}
    (hP : P ∈ Fischer.harmonic (σ := Fin 4) j) :
    Fischer.linSubst (leftMulMatrix c) P ∈ Fischer.harmonic (σ := Fin 4) j := by
  obtain ⟨r, u, hu, rfl⟩ := exists_smul_unit c
  rw [linSubst_leftMul_smul hP.1]
  exact Submodule.smul_mem _ _
    (Fischer.linSubst_mem_harmonic _ (leftMulMatrix_transpose_mul hu) hP)

/-- The left substitution `L_c : P ↦ P(c x)` on the harmonic polynomials of degree `j`. -/
def leftSubst (j : ℕ) (c : ℍ) : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j) :=
  (Fischer.linSubst (leftMulMatrix c)).toLinearMap.restrict fun _ hP => linSubst_leftMul_mem hP

theorem leftSubst_apply (j : ℕ) (c : ℍ) (P : Fischer.harmonic (σ := Fin 4) j) :
    (leftSubst j c P : MvPolynomial (Fin 4) ℝ) = Fischer.linSubst (leftMulMatrix c) P := rfl

theorem leftSubst_mul (j : ℕ) (c d : ℍ) : leftSubst j c * leftSubst j d = leftSubst j (d * c) := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  rw [Module.End.mul_apply, leftSubst_apply, leftSubst_apply, leftSubst_apply,
    Fischer.linSubst_linSubst, leftMulMatrix_mul]

theorem leftSubst_one (j : ℕ) : leftSubst j 1 = 1 := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  rw [leftSubst_apply, leftMulMatrix_one, Fischer.linSubst_one]
  rfl

theorem leftSubst_smul (j : ℕ) (r : ℝ) (u : ℍ) : leftSubst j (r • u) = r ^ j • leftSubst j u := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  rw [leftSubst_apply, linSubst_leftMul_smul P.2.1]
  rfl

/-- The span of the left substitutions. -/
def leftSpan (j : ℕ) : Submodule ℝ (Module.End ℝ (Fischer.harmonic (σ := Fin 4) j)) :=
  Submodule.span ℝ (Set.range (leftSubst j))

theorem mul_mem_leftSpan (j : ℕ) {A B : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j)}
    (hA : A ∈ leftSpan j) (hB : B ∈ leftSpan j) : A * B ∈ leftSpan j := by
  have h := Submodule.mul_mem_mul hA hB
  rw [leftSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rw [Set.mul_subset_iff]
  rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
  exact ⟨d * c, (leftSubst_mul j c d).symm⟩

/-- **The left algebra**: the span of the left substitutions, a subalgebra of `End(H_j)`. -/
def leftAlg (j : ℕ) : Subalgebra ℝ (Module.End ℝ (Fischer.harmonic (σ := Fin 4) j)) :=
  (leftSpan j).toSubalgebra (leftSubst_one j ▸ Submodule.subset_span ⟨1, rfl⟩)
    fun _ _ hA hB => mul_mem_leftSpan j hA hB

theorem mem_leftAlg {j : ℕ} {A : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j)} :
    A ∈ leftAlg j ↔ A ∈ leftSpan j := Iff.rfl

theorem leftSubst_mem_leftAlg (j : ℕ) (c : ℍ) : leftSubst j c ∈ leftAlg j :=
  Submodule.subset_span ⟨c, rfl⟩

/-! ### The frame operators lie in the left algebra -/

/-- The polynomial curve `t ↦ P((1 + t F) x)` as a polynomial in `t`. -/
def lineCurve (F : Matrix (Fin 4) (Fin 4) ℝ) :
    MvPolynomial (Fin 4) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Fin 4) ℝ) :=
  aeval fun i => Polynomial.C (∑ m, F i m • (X m : MvPolynomial (Fin 4) ℝ)) * Polynomial.X +
    Polynomial.C (X i)

theorem lineCurve_X (F : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    lineCurve F (X i) = Polynomial.C (∑ m, F i m • (X m : MvPolynomial (Fin 4) ℝ)) *
      Polynomial.X + Polynomial.C (X i) :=
  aeval_X _ _

theorem coeff_mul_linear (q : Polynomial (MvPolynomial (Fin 4) ℝ)) (a b : MvPolynomial (Fin 4) ℝ) :
    (q * (Polynomial.C a * Polynomial.X + Polynomial.C b)).coeff 0 = q.coeff 0 * b ∧
      (q * (Polynomial.C a * Polynomial.X + Polynomial.C b)).coeff 1 =
        q.coeff 0 * a + q.coeff 1 * b := by
  have h := Polynomial.coeff_mul_X (q * Polynomial.C a) 0
  rw [zero_add] at h
  constructor
  · rw [Polynomial.mul_coeff_zero]
    simp
  · rw [mul_add, Polynomial.coeff_add, ← mul_assoc, h, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_C]

/-- The constant and linear coefficients of the curve are `P` and `V_F P`. -/
theorem lineCurve_coeff (F : Matrix (Fin 4) (Fin 4) ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    (lineCurve F P).coeff 0 = P ∧ (lineCurve F P).coeff 1 = linVF F P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [lineCurve, aeval_C, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    exact ⟨rfl, rfl⟩
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp.1, hp.2, hq.1, hq.2, map_add]
    exact ⟨rfl, rfl⟩
  | mul_X p i hp =>
    rw [map_mul, lineCurve_X, (coeff_mul_linear _ _ _).1, (coeff_mul_linear _ _ _).2, hp.1, hp.2,
      Derivation.leibniz, linVF_X, smul_eq_mul, smul_eq_mul]
    exact ⟨rfl, by ring⟩

theorem linSubst_one_add_smul_X (F : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) (i : Fin 4) :
    Fischer.linSubst (1 + t • F) (X i) =
      (∑ m, F i m • (X m : MvPolynomial (Fin 4) ℝ)) * C t + X i := by
  rw [Fischer.linSubst_X]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, add_smul,
    Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    mul_smul, ← Finset.smul_sum]
  rw [smul_eq_C_mul, mul_comm, add_comm]
  simp

/-- Evaluating the curve at `t` gives the substitution by `1 + t F`. -/
theorem lineCurve_eval (F : Matrix (Fin 4) (Fin 4) ℝ) (t : ℝ) (P : MvPolynomial (Fin 4) ℝ) :
    (lineCurve F P).eval (C t) = Fischer.linSubst (1 + t • F) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [lineCurve, aeval_C, Polynomial.algebraMap_apply, Polynomial.eval_C, Fischer.linSubst,
      aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, lineCurve_X, linSubst_one_add_smul_X,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]

/-- The curve has degree at most the total degree. -/
theorem natDegree_lineCurve_le {F : Matrix (Fin 4) (Fin 4) ℝ} {P : MvPolynomial (Fin 4) ℝ}
    {j : ℕ} (hP : P.IsHomogeneous j) : (lineCurve F P).natDegree ≤ j := by
  rw [lineCurve, aeval_def, eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hdeg : ∑ i, d i = j := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    have h' : d.degree = j := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    rw [← Finsupp.degree_eq_sum]
    exact h'
  rw [← Algebra.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  rw [← hdeg]
  refine Finset.sum_le_sum fun i _ => (Polynomial.natDegree_pow_le).trans ?_
  calc d i * (Polynomial.C (∑ m, F i m • (X m : MvPolynomial (Fin 4) ℝ)) * Polynomial.X +
        Polynomial.C (X i)).natDegree ≤ d i * 1 :=
        Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le
    _ = d i := mul_one _

/-- The `k`-th coefficient of the curve as a linear map `H_j → ℝ[x]`. -/
def curveCoeff (F : Matrix (Fin 4) (Fin 4) ℝ) (j k : ℕ) :
    Fischer.harmonic (σ := Fin 4) j →ₗ[ℝ] MvPolynomial (Fin 4) ℝ where
  toFun P := (lineCurve F P).coeff k
  map_add' P Q := by
    rw [Submodule.coe_add, map_add, Polynomial.coeff_add]
  map_smul' c P := by
    rw [Submodule.coe_smul, map_smul, Polynomial.coeff_smul, RingHom.id_apply]

/-- Composition with the inclusion `H_j ⊆ ℝ[x]`. -/
def toPolyMap (j : ℕ) :
    Module.End ℝ (Fischer.harmonic (σ := Fin 4) j) →ₗ[ℝ]
      (Fischer.harmonic (σ := Fin 4) j →ₗ[ℝ] MvPolynomial (Fin 4) ℝ) where
  toFun A := (Fischer.harmonic (σ := Fin 4) j).subtype ∘ₗ A
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _

theorem toPolyMap_injective (j : ℕ) : Function.Injective (toPolyMap j) := by
  intro A B h
  refine LinearMap.ext fun P => Subtype.ext ?_
  exact LinearMap.congr_fun h P

theorem leftMulMatrix_one_add_smul (t : ℝ) (q : ℍ) :
    leftMulMatrix (1 + t • q) = 1 + t • leftMulMatrix q := by
  rw [leftMulMatrix_add, leftMulMatrix_one, leftMulMatrix_smul]

theorem sum_curveCoeff (r : Fin 3) (j : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (j + 2), t ^ k • curveCoeff (frameMat r) j k =
      toPolyMap j (leftSubst j (1 + t • unitQ r)) := by
  refine LinearMap.ext fun P => ?_
  rw [LinearMap.sum_apply]
  change ∑ k ∈ Finset.range (j + 2), t ^ k • (lineCurve (frameMat r) P).coeff k =
    Fischer.linSubst (leftMulMatrix (1 + t • unitQ r)) P
  rw [leftMulMatrix_one_add_smul, ← frameMat, ← lineCurve_eval,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((natDegree_lineCurve_le P.2.1).trans
      (Nat.le_succ j)))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, smul_eq_C_mul, mul_comm]

/-- **The frame operators lie in the left algebra.** -/
theorem frameOp_mem_leftAlg (j : ℕ) (r : Fin 3) : frameOp j r ∈ leftAlg j := by
  let S : Submodule ℝ (Fischer.harmonic (σ := Fin 4) j →ₗ[ℝ] MvPolynomial (Fin 4) ℝ) :=
    (leftSpan j).map (toPolyMap j)
  have hq := coeff_eq_zero_of_forall (j + 2) (fun k => S.mkQ (curveCoeff (frameMat r) j k))
    (fun t => by
      simp only [← map_smul, ← map_sum]
      rw [sum_curveCoeff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem (leftSubst_mem_leftAlg j _)) 1 (by omega)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨A, hA, hAe⟩ := Submodule.mem_map.mp hq
  have e : curveCoeff (frameMat r) j 1 = toPolyMap j (frameOp j r) := by
    refine LinearMap.ext fun P => ?_
    exact (lineCurve_coeff (frameMat r) P).2
  rw [e] at hAe
  rw [← toPolyMap_injective j hAe]
  exact hA

/-! ### Factorization of traces against the right substitutions -/

/-- `P ↦ P(x b̄)` on `H_j`. -/
abbrev rightSubst {b : ℍ} (hb : Quaternion.normSq b = 1) (j : ℕ) :
    Module.End ℝ (Fischer.harmonic (σ := Fin 4) j) :=
  Fischer.substHarm (rightConjMulMatrix b) (rightConjMulMatrix_transpose_mul hb) j

theorem chebVal_one_eq (j : ℕ) : chebVal 1 j = j + 1 := by
  rw [chebVal, Polynomial.Chebyshev.U_eval_one]
  push_cast
  rfl

theorem leftSubst_unit_mul_rightSubst {u b : ℍ} (hu : Quaternion.normSq u = 1)
    (hb : Quaternion.normSq b = 1) (j : ℕ) :
    leftSubst j u * rightSubst hb j = Fischer.substHarm (twoMat u b) (twoMat_transpose_mul hu hb) j := by
  refine LinearMap.ext fun P => Subtype.ext ?_
  rw [Module.End.mul_apply, leftSubst_apply, Fischer.substHarm_apply, Fischer.substHarm_apply,
    Fischer.linSubst_linSubst, twoMat, leftMul_comm_rightConj]

theorem trace_leftSubst_unit {u : ℍ} (hu : Quaternion.normSq u = 1) (j : ℕ) :
    LinearMap.trace ℝ _ (leftSubst j u) = chebVal u.re j * (j + 1) := by
  have h1 : Quaternion.normSq (1 : ℍ) = 1 := by simp
  have e : leftSubst j u = Fischer.substHarm (twoMat u 1) (twoMat_transpose_mul hu h1) j := by
    rw [← leftSubst_unit_mul_rightSubst hu h1]
    refine (mul_one _).symm.trans (congrArg _ ?_)
    refine LinearMap.ext fun P => Subtype.ext ?_
    rw [Fischer.substHarm_apply, rightConjMulMatrix_one, Fischer.linSubst_one]
    rfl
  rw [e, trace_harm_twoMat hu h1, Quaternion.re_one, chebVal_one_eq]

/-- **Trace factorization.** For `A` in the left algebra, `(j + 1) tr(A ∘ R_b) = tr(A) U_j(Re b)`. -/
theorem trace_mul_rightSubst {j : ℕ} {A : Module.End ℝ (Fischer.harmonic (σ := Fin 4) j)}
    (hA : A ∈ leftAlg j) {b : ℍ} (hb : Quaternion.normSq b = 1) :
    ((j : ℝ) + 1) * LinearMap.trace ℝ _ (A * rightSubst hb j) =
      LinearMap.trace ℝ _ A * chebVal b.re j := by
  rw [mem_leftAlg, leftSpan] at hA
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨r, u, hu, rfl⟩ := exists_smul_unit c
    rw [leftSubst_smul, smul_mul_assoc, map_smul, map_smul, leftSubst_unit_mul_rightSubst hu hb,
      trace_harm_twoMat hu hb, trace_leftSubst_unit hu, smul_eq_mul, smul_eq_mul]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_mul x y (rightSubst hb j), map_add, map_add, mul_add, hx, hy, add_mul]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_left_comm, hx, mul_assoc]

end TwoSidedChar

end IndexTheory

end
