import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A continuous square root of a family of positive operators

On a finite-dimensional real inner product space `E`, a positive symmetric operator `T` has the
square root `sqrtOp T = Σᵢ √λᵢ ⟪eᵢ, ·⟫ eᵢ` (eigenvector basis). For a continuous family `G x` of
positive symmetric operators on a compact space, `x ↦ sqrtOp (G x)` is continuous (uniform polynomial
approximation of `√` on `[0, Λ]`, Weierstrass), and `B_x = sqrtOp (G x)` satisfies
`⟪B_x u, B_x v⟫ = ⟪u, G x v⟫`.
-/

noncomputable section

open Set Filter Topology Polynomial
open scoped InnerProductSpace

namespace IndexTheory

namespace FibreSqrt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The diagonal operator `v ↦ Σᵢ cᵢ ⟪eᵢ, v⟫ eᵢ` in an orthonormal basis. -/
def diagOp {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (c : Fin n → ℝ) : E →L[ℝ] E :=
  ∑ i, c i • (innerSL ℝ (e i)).smulRight (e i)

theorem diagOp_apply {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (c : Fin n → ℝ) (v : E) :
    diagOp e c v = ∑ i, (c i * ⟪e i, v⟫_ℝ) • e i := by
  simp [diagOp, mul_smul]

theorem diagOp_basis {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (c : Fin n → ℝ) (j : Fin n) :
    diagOp e c (e j) = c j • e j := by
  rw [diagOp_apply, Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow, mul_one]
  · intro i _ hij
    rw [e.orthonormal.2 hij, mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Two operators agreeing on an orthonormal basis are equal. -/
theorem ext_basis {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) {A B : E →L[ℝ] E}
    (h : ∀ j, A (e j) = B (e j)) : A = B :=
  ContinuousLinearMap.coe_injective (e.toBasis.ext fun j => by simpa using h j)

/-- Norm bound: `‖diagOp e c‖ ≤ M` when `|cᵢ| ≤ M`. -/
theorem norm_diagOp_le {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (c : Fin n → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hc : ∀ i, |c i| ≤ M) : ‖diagOp e c‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun v => ?_
  have h1 : ‖diagOp e c v‖ ^ 2 = ∑ i, (c i * ⟪e i, v⟫_ℝ) ^ 2 := by
    rw [diagOp_apply, ← e.repr.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt
      (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e.repr_apply_apply, inner_sum, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
    · intro j _ hji
      rw [real_inner_smul_right, e.orthonormal.2 (Ne.symm hji), mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : ‖v‖ ^ 2 = ∑ i, ⟪e i, v⟫_ℝ ^ 2 := by
    rw [← e.repr.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt
      (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have h3 : ‖diagOp e c v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [h1, mul_pow, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2)
      (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

theorem diagOp_sub {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (c d : Fin n → ℝ) :
    diagOp e c - diagOp e d = diagOp e (c - d) :=
  ext_basis e fun j => by
    rw [sub_apply, diagOp_basis, diagOp_basis, diagOp_basis, Pi.sub_apply,
      sub_smul]

theorem diagOp_comp {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (c d : Fin n → ℝ) :
    (diagOp e c).comp (diagOp e d) = diagOp e (c * d) :=
  ext_basis e fun j => by
    rw [ContinuousLinearMap.comp_apply, diagOp_basis, map_smul, diagOp_basis, diagOp_basis,
      smul_smul, Pi.mul_apply, mul_comm]

theorem inner_diagOp {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (c : Fin n → ℝ) (u v : E) :
    ⟪diagOp e c u, v⟫_ℝ = ⟪u, diagOp e c v⟫_ℝ := by
  rw [diagOp_apply, diagOp_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u (e i)]
  ring

theorem pow_apply_of_eigen {T : E →L[ℝ] E} {v : E} {lam : ℝ} (h : T v = lam • v) (k : ℕ) :
    (T ^ k) v = lam ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    show T ((T ^ k) v) = _
    rw [ih, map_smul, h, smul_smul, pow_succ]

theorem aeval_apply_of_eigen {T : E →L[ℝ] E} {v : E} {lam : ℝ} (h : T v = lam • v) (p : ℝ[X]) :
    (aeval T p) v = p.eval lam • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_apply, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul]
    show a • ((T ^ k) v) = _
    rw [pow_apply_of_eigen h, eval_monomial, smul_smul]

theorem aeval_eq_diagOp {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) {T : E →L[ℝ] E}
    {lam : Fin n → ℝ} (hT : ∀ j, T (e j) = lam j • e j) (p : ℝ[X]) :
    aeval T p = diagOp e (fun j => p.eval (lam j)) :=
  ext_basis e fun j => by rw [aeval_apply_of_eigen (hT j), diagOp_basis]

variable [FiniteDimensional ℝ E]

/-- The square root of a symmetric operator (zero if not symmetric); meaningful for positive
symmetric operators. -/
def sqrtOp (T : E →L[ℝ] E) : E →L[ℝ] E := by
  classical
  exact if hT : (T : E →ₗ[ℝ] E).IsSymmetric then
    diagOp (hT.eigenvectorBasis rfl) (fun i => Real.sqrt (hT.eigenvalues rfl i))
  else 0

theorem sqrtOp_eq {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) :
    sqrtOp T = diagOp (hT.eigenvectorBasis rfl) (fun i => Real.sqrt (hT.eigenvalues rfl i)) := by
  classical
  rw [sqrtOp, dite_eq_left_of_eq_true (eq_true hT)]

theorem apply_eigen {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (j : Fin (Module.finrank ℝ E)) :
    T (hT.eigenvectorBasis rfl j) = hT.eigenvalues rfl j • hT.eigenvectorBasis rfl j := by
  have h := hT.apply_eigenvectorBasis rfl j
  exact h

theorem eigenvalue_nonneg {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ) (j : Fin (Module.finrank ℝ E)) : 0 ≤ hT.eigenvalues rfl j := by
  have h := hpos (hT.eigenvectorBasis rfl j)
  rwa [apply_eigen hT j, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (hT.eigenvectorBasis rfl).orthonormal.1 j, one_pow, mul_one] at h

theorem abs_eigenvalue_le {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    (j : Fin (Module.finrank ℝ E)) : |hT.eigenvalues rfl j| ≤ ‖T‖ := by
  have h := T.le_opNorm (hT.eigenvectorBasis rfl j)
  rwa [apply_eigen hT j, norm_smul, (hT.eigenvectorBasis rfl).orthonormal.1 j, mul_one, mul_one,
    Real.norm_eq_abs] at h

/-- `√T ∘ √T = T` for positive symmetric `T`. -/
theorem sqrtOp_comp_self {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ) : (sqrtOp T).comp (sqrtOp T) = T := by
  rw [sqrtOp_eq hT, diagOp_comp]
  refine ext_basis (hT.eigenvectorBasis rfl) fun j => ?_
  rw [diagOp_basis, apply_eigen hT j, Pi.mul_apply, Real.mul_self_sqrt (eigenvalue_nonneg hT hpos j)]

/-- `√T` is symmetric. -/
theorem inner_sqrtOp (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (u v : E) :
    ⟪sqrtOp T u, v⟫_ℝ = ⟪u, sqrtOp T v⟫_ℝ := by
  rw [sqrtOp_eq hT]; exact inner_diagOp _ _ u v

/-- `⟪√T u, √T v⟫ = ⟪u, T v⟫`. -/
theorem inner_sqrtOp_sqrtOp {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ) (u v : E) :
    ⟪sqrtOp T u, sqrtOp T v⟫_ℝ = ⟪u, T v⟫_ℝ := by
  rw [inner_sqrtOp T hT, ← ContinuousLinearMap.comp_apply, sqrtOp_comp_self hT hpos]

/-- Polynomial approximation of the square root. -/
theorem norm_sqrtOp_sub_aeval_le {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ v, 0 ≤ ⟪T v, v⟫_ℝ) {Λ ε : ℝ} (hε : 0 ≤ ε) (hΛ : ‖T‖ ≤ Λ) (p : ℝ[X])
    (hp : ∀ x ∈ Icc 0 Λ, |p.eval x - Real.sqrt x| ≤ ε) :
    ‖sqrtOp T - aeval T p‖ ≤ ε := by
  rw [sqrtOp_eq hT, aeval_eq_diagOp (hT.eigenvectorBasis rfl) (apply_eigen hT), diagOp_sub]
  refine norm_diagOp_le _ _ hε fun j => ?_
  rw [Pi.sub_apply, abs_sub_comm]
  exact hp _ ⟨eigenvalue_nonneg hT hpos j,
    (le_abs_self _).trans ((abs_eigenvalue_le hT j).trans hΛ)⟩

/-- **Continuity of the square root of a continuous family of positive operators.** -/
theorem continuous_sqrtOp {X : Type*} [TopologicalSpace X] [CompactSpace X] {G : X → (E →L[ℝ] E)}
    (hG : Continuous G) (hsym : ∀ x, (G x : E →ₗ[ℝ] E).IsSymmetric)
    (hpos : ∀ x v, 0 ≤ ⟪G x v, v⟫_ℝ) : Continuous fun x => sqrtOp (G x) := by
  obtain ⟨Λ, hΛ⟩ := isCompact_univ.exists_bound_of_continuousOn (E := E →L[ℝ] E) hG.continuousOn
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 Λ Real.sqrt
    Real.continuous_sqrt.continuousOn (ε / 3) (by linarith)
  have happrox : ∀ x, ‖sqrtOp (G x) - aeval (G x) p‖ ≤ ε / 3 := fun x =>
    norm_sqrtOp_sub_aeval_le (hsym x) (hpos x) (by linarith) (hΛ x (mem_univ x)) p
      (fun y hy => (hp y hy).le)
  have hcont : Continuous fun x => aeval (G x) p := (Polynomial.continuous_aeval p).comp hG
  filter_upwards [Metric.tendsto_nhds.mp (hcont.tendsto x₀) (ε / 3) (by linarith)] with x h1
  rw [dist_eq_norm] at h1 ⊢
  calc ‖sqrtOp (G x) - sqrtOp (G x₀)‖
      = ‖(sqrtOp (G x) - aeval (G x) p) + (aeval (G x) p - aeval (G x₀) p) +
          (aeval (G x₀) p - sqrtOp (G x₀))‖ := by congr 1; abel
    _ ≤ ‖sqrtOp (G x) - aeval (G x) p‖ + ‖aeval (G x) p - aeval (G x₀) p‖ +
          ‖aeval (G x₀) p - sqrtOp (G x₀)‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have h3 := happrox x₀
        rw [norm_sub_rev] at h3
        linarith [happrox x]
    _ = ε := by ring

end FibreSqrt

section FibreIsometry
open FibreSqrt

variable {𝔾 : Type*} [NormedAddCommGroup 𝔾] [NormedSpace ℝ 𝔾] [FiniteDimensional ℝ 𝔾]
  {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The Gram operator of a pairing on `𝔾`, transported to Euclidean space. -/
def gramOp (φ : 𝔾 ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾))) (P : 𝔾 →L[ℝ] 𝔾 →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾)) →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾)) :=
  ∑ i, (((P.flip (φ.symm (EuclideanSpace.basisFun _ ℝ i))).comp
    (φ.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾)) →L[ℝ] 𝔾)).smulRight
      (EuclideanSpace.basisFun _ ℝ i))

omit [FiniteDimensional ℝ 𝔾] in
theorem inner_gramOp (φ : 𝔾 ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾)))
    (P : 𝔾 →L[ℝ] 𝔾 →L[ℝ] ℝ) (v w : EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾))) :
    ⟪gramOp φ P v, w⟫_ℝ = P (φ.symm v) (φ.symm w) := by
  set e := EuclideanSpace.basisFun (Fin (Module.finrank ℝ 𝔾)) ℝ
  have hw : w = ∑ i, ⟪e i, w⟫_ℝ • e i := (e.sum_repr' w).symm
  simp only [gramOp, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, sum_inner, real_inner_smul_left]
  conv_rhs => rw [hw]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, real_inner_comm, mul_comm]
  rfl

/-- **A continuous fibre isometry for a positive pairing.** For a continuous family of symmetric
positive semidefinite pairings `P_x` on a finite-dimensional space `𝔾`, there is a continuous family
`B_x : 𝔾 →L ℝᴺ` with `⟪B_x u, B_x v⟫ = P_x(u, v)`. -/
theorem exists_fibre_isometry (P : X → 𝔾 →L[ℝ] 𝔾 →L[ℝ] ℝ) (hP : Continuous P)
    (hsymm : ∀ x u v, P x u v = P x v u) (hpos : ∀ x u, 0 ≤ P x u u) :
    ∃ B : X → (𝔾 →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾))), Continuous B ∧
      ∀ x u v, ⟪B x u, B x v⟫_ℝ = P x u v := by
  let φ : 𝔾 ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let G : X → _ := fun x => gramOp φ (P x)
  have hGs : ∀ x, (G x : EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾))).IsSymmetric := by
    intro x v w
    change ⟪G x v, w⟫_ℝ = ⟪v, G x w⟫_ℝ
    rw [inner_gramOp, real_inner_comm, inner_gramOp, hsymm]
  have hGp : ∀ x v, 0 ≤ ⟪G x v, v⟫_ℝ := fun x v => by
    rw [inner_gramOp]; exact hpos x _
  have hGc : Continuous G := by
    refine continuous_clm_apply.mpr fun v => ?_
    simp only [G, gramOp, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
    exact continuous_finsetSum _ fun i _ =>
      ((hP.clm_apply continuous_const).clm_apply continuous_const).smul continuous_const
  have hB : Continuous fun x => (sqrtOp (G x)).comp φ.toContinuousLinearMap :=
    ((ContinuousLinearMap.compL ℝ 𝔾 (EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾)))
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ 𝔾)))).flip φ.toContinuousLinearMap).continuous.comp
      (continuous_sqrtOp hGc hGs hGp)
  refine ⟨fun x => (sqrtOp (G x)).comp φ.toContinuousLinearMap, hB, fun x u v => ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [inner_sqrtOp_sqrtOp (hGs x) (hGp x), real_inner_comm, inner_gramOp, hsymm]
  simp

end FibreIsometry

end IndexTheory
