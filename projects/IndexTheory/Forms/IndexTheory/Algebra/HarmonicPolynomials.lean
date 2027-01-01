import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Trace

/-!
# The Fischer decomposition of homogeneous polynomials

For real polynomials in finitely many variables, the Fischer form
`⟨P, Q⟩ = Σ_α α! P_α Q_α` is positive definite and makes multiplication by `X_i` adjoint to
`∂/∂X_i`; hence multiplication by `q = Σ X_i²` is adjoint to the Laplacian `Δ = Σ ∂_i²`. It
follows that the homogeneous polynomials of degree `d + 2` split as
`P_{d+2} = H_{d+2} ⊕ q · P_d`, with `H` the harmonic (`Δ = 0`) ones.
-/

noncomputable section

open MvPolynomial Finsupp

namespace IndexTheory

namespace Fischer

variable {σ : Type*} [Fintype σ]

/-- The Fischer weight `α! = Π_i (α i)!`. -/
def weight (α : σ →₀ ℕ) : ℝ := ∏ j, ((α j).factorial : ℝ)

theorem weight_pos (α : σ →₀ ℕ) : 0 < weight α :=
  Finset.prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _

theorem weight_add_single (β : σ →₀ ℕ) (i : σ) :
    weight (β + single i 1) = ((β i : ℝ) + 1) * weight β := by
  classical
  unfold weight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ((β j).factorial : ℝ)) (Finset.mem_univ i)]
  have h1 : (β + Finsupp.single i 1 : σ →₀ ℕ) i = β i + 1 := by simp
  have h2 : ∀ j ∈ Finset.univ.erase i, (β + Finsupp.single i 1 : σ →₀ ℕ) j = β j := by
    intro j hj
    simp [Ne.symm (Finset.ne_of_mem_erase hj)]
  rw [Finset.prod_congr rfl fun j hj => by rw [h2 j hj], h1, Nat.factorial_succ]
  push_cast
  ring

/-- The Fischer form `⟨P, Q⟩ = Σ_α α! P_α Q_α`. -/
def form (P Q : MvPolynomial σ ℝ) : ℝ :=
  ∑ α ∈ P.support, weight α * P.coeff α * Q.coeff α

theorem form_eq_sum (P Q : MvPolynomial σ ℝ) {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    form P Q = ∑ α ∈ s, weight α * P.coeff α * Q.coeff α := by
  unfold form
  refine Finset.sum_subset hs fun α _ hα => ?_
  rw [MvPolynomial.notMem_support_iff.mp hα]
  ring

theorem form_comm (P Q : MvPolynomial σ ℝ) : form P Q = form Q P := by
  classical
  rw [form_eq_sum P Q (Finset.subset_union_left (s₂ := Q.support)),
    form_eq_sum Q P (Finset.subset_union_right (s₁ := P.support))]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem form_add_left (P P' Q : MvPolynomial σ ℝ) :
    form (P + P') Q = form P Q + form P' Q := by
  classical
  have hs : (P + P').support ⊆ P.support ∪ P'.support := MvPolynomial.support_add
  rw [form_eq_sum _ _ hs, form_eq_sum P Q (Finset.subset_union_left (s₂ := P'.support)),
    form_eq_sum P' Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show (P + P').coeff α = P.coeff α + P'.coeff α by simp]
  ring

theorem form_add_right (P Q Q' : MvPolynomial σ ℝ) :
    form P (Q + Q') = form P Q + form P Q' := by
  rw [form_comm, form_add_left, form_comm Q, form_comm Q']

theorem form_smul_left (c : ℝ) (P Q : MvPolynomial σ ℝ) :
    form (c • P) Q = c * form P Q := by
  rw [form_eq_sum _ _ MvPolynomial.support_smul, form, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  ring

theorem form_sum_left {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial σ ℝ)
    (Q : MvPolynomial σ ℝ) : form (∑ k ∈ s, P k) Q = ∑ k ∈ s, form (P k) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, form_add_left, ih]

theorem form_sum_right {ι : Type*} (s : Finset ι) (P : MvPolynomial σ ℝ)
    (Q : ι → MvPolynomial σ ℝ) : form P (∑ k ∈ s, Q k) = ∑ k ∈ s, form P (Q k) := by
  rw [form_comm, form_sum_left]
  exact Finset.sum_congr rfl fun k _ => form_comm _ _

theorem form_self_pos {P : MvPolynomial σ ℝ} (hP : P ≠ 0) : 0 < form P P := by
  unfold form
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hP
  have hαs : α ∈ P.support := MvPolynomial.mem_support_iff.mpr hα
  refine Finset.sum_pos' (fun β _ => ?_) ⟨α, hαs, ?_⟩
  · have := weight_pos β
    rw [mul_assoc]
    exact mul_nonneg this.le (mul_self_nonneg _)
  · rw [mul_assoc]
    exact mul_pos (weight_pos α) (mul_self_pos.mpr hα)

/-- **Adjointness:** `⟨X_i P, Q⟩ = ⟨P, ∂_i Q⟩`. -/
theorem form_X_mul (i : σ) (P Q : MvPolynomial σ ℝ) :
    form (X i * P) Q = form P (pderiv i Q) := by
  classical
  have hsupp : (X i * P).support ⊆ P.support.image (fun β => β + single i 1) := by
    intro α hα
    rw [MvPolynomial.mem_support_iff, coeff_X_mul'] at hα
    split_ifs at hα with h
    · rw [Finset.mem_image]
      refine ⟨α - single i 1, MvPolynomial.mem_support_iff.mpr hα, ?_⟩
      have hle : single i 1 ≤ α := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)
      exact tsub_add_cancel_of_le hle
    · exact absurd rfl hα
  rw [form_eq_sum _ _ hsupp, Finset.sum_image (fun a _ b _ h => add_right_cancel h), form]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [add_comm β, coeff_X_mul, coeff_pderiv, add_comm (single i 1) β, weight_add_single]
  ring

/-- The Laplacian `Δ = Σ_i ∂_i²`. -/
def laplacian : MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

theorem laplacian_apply (Q : MvPolynomial σ ℝ) :
    laplacian Q = ∑ i, pderiv i (pderiv i Q) := by
  simp [laplacian]

/-- The quadratic `q = Σ_i X_i²`. -/
def quadric : MvPolynomial σ ℝ := ∑ i, X i * X i

/-- **Adjointness:** `⟨q P, Q⟩ = ⟨P, Δ Q⟩`. -/
theorem form_quadric_mul (P Q : MvPolynomial σ ℝ) :
    form (quadric * P) Q = form P (laplacian Q) := by
  rw [quadric, Finset.sum_mul, form_sum_left, laplacian_apply, form_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, form_X_mul, form_X_mul]

theorem quadric_isHomogeneous : (quadric : MvPolynomial σ ℝ).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

theorem quadric_ne_zero [Nonempty σ] : (quadric : MvPolynomial σ ℝ) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ : σ => (1 : ℝ)) h
  simp only [quadric, map_sum, map_mul, MvPolynomial.eval_X, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, map_zero] at this
  have hc : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  linarith

/-- The harmonic homogeneous polynomials of degree `d`. -/
def harmonic (d : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) :=
  homogeneousSubmodule σ ℝ d ⊓ LinearMap.ker laplacian

/-- `q · P_d`. -/
def quadricMul (d : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) :=
  (homogeneousSubmodule σ ℝ d).map (LinearMap.mulLeft ℝ quadric)

theorem quadricMul_le (d : ℕ) :
    quadricMul (σ := σ) d ≤ homogeneousSubmodule σ ℝ (d + 2) := by
  rintro _ ⟨R, hR, rfl⟩
  simpa [add_comm] using quadric_isHomogeneous.mul hR

/-- Harmonic polynomials are Fischer-orthogonal to `q · P_d`. -/
theorem harmonic_inf_quadricMul (d : ℕ) :
    harmonic (σ := σ) (d + 2) ⊓ quadricMul d = ⊥ := by
  rw [eq_bot_iff]
  rintro P ⟨⟨_, hΔ⟩, ⟨R, _, rfl⟩⟩
  rw [Submodule.mem_bot]
  by_contra hne
  have hpos := form_self_pos hne
  have hΔ' : laplacian (quadric * R) = 0 := LinearMap.mem_ker.mp hΔ
  change 0 < form (quadric * R) (quadric * R) at hpos
  rw [form_quadric_mul, hΔ'] at hpos
  simp [form] at hpos

theorem laplacian_mem (d : ℕ) {P : MvPolynomial σ ℝ}
    (hP : P ∈ homogeneousSubmodule σ ℝ (d + 2)) : laplacian P ∈ homogeneousSubmodule σ ℝ d := by
  rw [laplacian_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h1 := (hP : P.IsHomogeneous (d + 2)).pderiv (i := i)
  have h2 := h1.pderiv (i := i)
  simpa using h2

instance (d : ℕ) [Finite σ] : FiniteDimensional ℝ (homogeneousSubmodule σ ℝ d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg σ ℝ d)

/-- **The Fischer decomposition** `P_{d+2} = H_{d+2} ⊕ q · P_d`. -/
theorem harmonic_sup_quadricMul [Nonempty σ] (d : ℕ) :
    harmonic (σ := σ) (d + 2) ⊔ quadricMul d = homogeneousSubmodule σ ℝ (d + 2) := by
  set V := homogeneousSubmodule σ ℝ (d + 2)
  set W := homogeneousSubmodule σ ℝ d
  have hle : harmonic (σ := σ) (d + 2) ⊔ quadricMul d ≤ V :=
    sup_le inf_le_left (quadricMul_le d)
  -- the Laplacian `V → W` and multiplication by `q`, `W → V`
  let Δd : V →ₗ[ℝ] W := laplacian.restrict (fun P hP => laplacian_mem d hP)
  let md : W →ₗ[ℝ] V := (LinearMap.mulLeft ℝ quadric).restrict
    (fun R hR => quadricMul_le d ⟨R, hR, rfl⟩)
  have hmd : Function.Injective md := by
    intro R R' h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [md, LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply] at h'
    exact mul_left_cancel₀ quadric_ne_zero h'
  have hker : (LinearMap.ker Δd).map V.subtype = harmonic (d + 2) := by
    ext P
    constructor
    · rintro ⟨⟨P, hP⟩, hk, rfl⟩
      refine ⟨hP, ?_⟩
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hk)
      exact LinearMap.mem_ker.mpr this
    · rintro ⟨hP, hk⟩
      exact ⟨⟨P, hP⟩, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp hk)), rfl⟩
  have hrange : (LinearMap.range md).map V.subtype = quadricMul d := by
    ext P
    constructor
    · rintro ⟨_, ⟨R, rfl⟩, rfl⟩
      exact ⟨R, R.2, rfl⟩
    · rintro ⟨R, hR, rfl⟩
      exact ⟨md ⟨R, hR⟩, ⟨⟨R, hR⟩, rfl⟩, rfl⟩
  have hdim1 := LinearMap.finrank_range_add_finrank_ker Δd
  have hdim2 : Module.finrank ℝ (LinearMap.range md) = Module.finrank ℝ W :=
    LinearMap.finrank_range_of_inj hmd
  have hdim3 : Module.finrank ℝ (LinearMap.range Δd) ≤ Module.finrank ℝ W :=
    Submodule.finrank_le _
  have hH : Module.finrank ℝ (harmonic (σ := σ) (d + 2)) = Module.finrank ℝ (LinearMap.ker Δd) := by
    rw [← hker]
    exact (Submodule.equivMapOfInjective _ V.injective_subtype _).finrank_eq.symm
  have hQ : Module.finrank ℝ (quadricMul (σ := σ) d) = Module.finrank ℝ (LinearMap.range md) := by
    rw [← hrange]
    exact (Submodule.equivMapOfInjective _ V.injective_subtype _).finrank_eq.symm
  have : FiniteDimensional ℝ (harmonic (σ := σ) (d + 2)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional ℝ (quadricMul (σ := σ) d) :=
    Submodule.finiteDimensional_of_le (quadricMul_le d)
  have hinf := harmonic_inf_quadricMul (σ := σ) d
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (harmonic (σ := σ) (d + 2))
    (quadricMul d)
  rw [hinf, finrank_bot, add_zero] at hsum
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [hsum, hH, hQ, hdim2]
  omega

/-- Every homogeneous polynomial of degree `d + 2` is harmonic plus `q` times one of degree
`d`. -/
theorem exists_harmonic_add_quadric_mul [Nonempty σ] (d : ℕ) {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous (d + 2)) :
    ∃ h R, h ∈ harmonic (σ := σ) (d + 2) ∧ R.IsHomogeneous d ∧ P = h + quadric * R := by
  have hP' : P ∈ harmonic (σ := σ) (d + 2) ⊔ quadricMul d := by
    rw [harmonic_sup_quadricMul]
    exact hP
  obtain ⟨h, hh, Q, ⟨R, hR, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hP'
  exact ⟨h, R, hh, hR, by rw [← hsum]; rfl⟩


/-! ### Linear substitutions -/

section Subst

/-- The linear substitution `(linSubst A P)(x) = P(A x)`. -/
def linSubst (A : Matrix σ σ ℝ) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval fun i => ∑ k, A i k • X k

theorem linSubst_X (A : Matrix σ σ ℝ) (i : σ) : linSubst A (X i) = ∑ k, A i k • X k :=
  aeval_X _ _

theorem linSubst_linSubst (A B : Matrix σ σ ℝ) (P : MvPolynomial σ ℝ) :
    linSubst A (linSubst B P) = linSubst (B * A) P := by
  rw [linSubst, linSubst, linSubst, comp_aeval_apply]
  congr 2
  funext i
  simp only [map_sum, map_smul, aeval_X, Matrix.mul_apply, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  exact Finset.sum_comm

theorem linSubst_one [DecidableEq σ] (P : MvPolynomial σ ℝ) : linSubst 1 P = P := by
  have h : (fun i => ∑ k, (1 : Matrix σ σ ℝ) i k • (X k : MvPolynomial σ ℝ)) = X := by
    funext i
    simp [Matrix.one_apply]
  rw [linSubst, h, aeval_X_left_apply]

theorem linSubst_isHomogeneous (A : Matrix σ σ ℝ) {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) : (linSubst A P).IsHomogeneous d := by
  have h := hP.aeval (fun i => ∑ k, A i k • (X k : MvPolynomial σ ℝ))
    (fun i => IsHomogeneous.sum _ _ _ fun k _ => by
      rw [smul_eq_C_mul]
      exact (isHomogeneous_X ℝ k).C_mul _)
  rw [one_mul] at h
  exact h

private theorem pderiv_linForm (A : Matrix σ σ ℝ) (i j : σ) :
    pderiv i (∑ k, A j k • (X k : MvPolynomial σ ℝ)) = C (A j i) := by
  classical
  simp [smul_eq_C_mul, Pi.single_apply]

/-- **Chain rule:** `∂_i (P ∘ A) = Σ_k A_{ki} (∂_k P) ∘ A`. -/
theorem pderiv_linSubst (A : Matrix σ σ ℝ) (i : σ) (P : MvPolynomial σ ℝ) :
    pderiv i (linSubst A P) = ∑ k, A k i • linSubst A (pderiv k P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [linSubst]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hk : ∀ k, linSubst A (pderiv k (p * X j)) =
        linSubst A (pderiv k p) * linSubst A (X j) + (if j = k then linSubst A p else 0) := by
      intro k
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, Pi.single_apply]
      split_ifs with h <;> simp
    rw [map_mul, pderiv_mul, hp, linSubst_X, pderiv_linForm]
    have hR : ∑ k, A k i • linSubst A (pderiv k (p * X j)) =
        (∑ k, A k i • linSubst A (pderiv k p)) * (∑ k, A j k • (X k : MvPolynomial σ ℝ)) +
          A j i • linSubst A p := by
      simp only [hk, linSubst_X, smul_add, Finset.sum_add_distrib, Finset.sum_mul, smul_mul_assoc]
      congr 1
      simp [smul_ite]
    rw [hR, smul_eq_C_mul (linSubst A p) (A j i), mul_comm (linSubst A p)]

end Subst


/-! ### Orthogonal substitutions -/

section Orthogonal

variable [DecidableEq σ] (A : Matrix σ σ ℝ)

/-- Orthogonal substitutions commute with the Laplacian. -/
theorem laplacian_linSubst (hA : A * A.transpose = 1) (P : MvPolynomial σ ℝ) :
    laplacian (linSubst A P) = linSubst A (laplacian P) := by
  classical
  rw [laplacian_apply, laplacian_apply, map_sum]
  simp only [pderiv_linSubst, map_sum, Derivation.map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ i, A k i * A l i = if k = l then 1 else 0 := by
    intro l
    have := congrFun (congrFun hA k) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [← Finset.sum_smul, h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Orthogonal substitutions fix `q = Σ X_i²`. -/
theorem linSubst_quadric (hA : A.transpose * A = 1) : linSubst A quadric = quadric := by
  classical
  rw [quadric, map_sum]
  simp only [map_mul, linSubst_X, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ i, A i l * A i k = if l = k then 1 else 0 := by
    intro l
    have := congrFun (congrFun hA l) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_smul, h x]]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem linSubst_mem_harmonic (hA : A.transpose * A = 1) {d : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P ∈ harmonic (σ := σ) d) : linSubst A P ∈ harmonic (σ := σ) d := by
  have hA' : A * A.transpose = 1 := mul_eq_one_comm.mp hA
  refine ⟨linSubst_isHomogeneous A hP.1, ?_⟩
  change laplacian (linSubst A P) = 0
  rw [laplacian_linSubst A hA', show laplacian P = 0 from hP.2, map_zero]

end Orthogonal


/-! ### Traces of substitutions on homogeneous and harmonic polynomials -/

section Traces

variable [DecidableEq σ] (A : Matrix σ σ ℝ)

/-- `P ↦ P ∘ A` on homogeneous polynomials of degree `d`. -/
def substHom (d : ℕ) : Module.End ℝ (homogeneousSubmodule σ ℝ d) :=
  (linSubst A).toLinearMap.restrict fun _ hP => linSubst_isHomogeneous A hP

omit [DecidableEq σ] in
theorem substHom_apply (d : ℕ) (P : homogeneousSubmodule σ ℝ d) :
    (substHom A d P : MvPolynomial σ ℝ) = linSubst A P := rfl

/-- `P ↦ P ∘ A` on harmonic polynomials of degree `d` (for orthogonal `A`). -/
def substHarm (hA : A.transpose * A = 1) (d : ℕ) : Module.End ℝ (harmonic (σ := σ) d) :=
  (linSubst A).toLinearMap.restrict fun _ hP => linSubst_mem_harmonic A hA hP

theorem substHarm_apply (hA : A.transpose * A = 1) (d : ℕ) (P : harmonic (σ := σ) d) :
    (substHarm A hA d P : MvPolynomial σ ℝ) = linSubst A P := rfl

private theorem trace_eq_of_intertwine' {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (e : M ≃ₗ[ℝ] N) (f : Module.End ℝ M) (g : Module.End ℝ N)
    (h : ∀ m, g (e m) = e (f m)) : LinearMap.trace ℝ N g = LinearMap.trace ℝ M f := by
  have : g = e.conj f := by
    ext n
    simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
    rw [← h, LinearEquiv.apply_symm_apply]
  rw [this, LinearMap.trace_conj']

instance (d : ℕ) : FiniteDimensional ℝ (harmonic (σ := σ) d) :=
  Submodule.finiteDimensional_of_le inf_le_left

/-- The Fischer splitting map `H_{d+2} × P_d → P_{d+2}`, `(h, R) ↦ h + q R`. -/
def fischerSplit (d : ℕ) :
    (harmonic (σ := σ) (d + 2)) × (homogeneousSubmodule σ ℝ d) →ₗ[ℝ]
      homogeneousSubmodule σ ℝ (d + 2) where
  toFun x := ⟨(x.1 : MvPolynomial σ ℝ) + quadric * (x.2 : MvPolynomial σ ℝ),
    Submodule.add_mem _ x.1.2.1 (quadricMul_le d ⟨x.2.1, x.2.2, rfl⟩)⟩
  map_add' x y := by
    apply Subtype.ext
    change ((x.1 : MvPolynomial σ ℝ) + (y.1 : MvPolynomial σ ℝ)) +
        quadric * ((x.2 : MvPolynomial σ ℝ) + (y.2 : MvPolynomial σ ℝ)) =
      ((x.1 : MvPolynomial σ ℝ) + quadric * (x.2 : MvPolynomial σ ℝ)) +
        ((y.1 : MvPolynomial σ ℝ) + quadric * (y.2 : MvPolynomial σ ℝ))
    ring
  map_smul' c x := by
    apply Subtype.ext
    change c • (x.1 : MvPolynomial σ ℝ) + quadric * (c • (x.2 : MvPolynomial σ ℝ)) =
      c • ((x.1 : MvPolynomial σ ℝ) + quadric * (x.2 : MvPolynomial σ ℝ))
    rw [smul_add, mul_smul_comm]

omit [DecidableEq σ] in
theorem fischerSplit_apply (d : ℕ) (x : (harmonic (σ := σ) (d + 2)) × (homogeneousSubmodule σ ℝ d)) :
    (fischerSplit d x : MvPolynomial σ ℝ) =
      (x.1 : MvPolynomial σ ℝ) + quadric * (x.2 : MvPolynomial σ ℝ) := rfl

omit [DecidableEq σ] in
theorem fischerSplit_bijective [Nonempty σ] (d : ℕ) :
    Function.Bijective (fischerSplit (σ := σ) d) := by
  constructor
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    rw [fischerSplit_apply, fischerSplit_apply] at h
    have hmem : (x.1 : MvPolynomial σ ℝ) - y.1 ∈ harmonic (σ := σ) (d + 2) ⊓ quadricMul d := by
      refine ⟨Submodule.sub_mem _ x.1.2 y.1.2, ⟨y.2 - x.2, Submodule.sub_mem _ y.2.2 x.2.2, ?_⟩⟩
      change quadric * ((y.2 : MvPolynomial σ ℝ) - (x.2 : MvPolynomial σ ℝ)) =
        (x.1 : MvPolynomial σ ℝ) - (y.1 : MvPolynomial σ ℝ)
      linear_combination -h
    rw [harmonic_inf_quadricMul, Submodule.mem_bot, sub_eq_zero] at hmem
    have h2 : quadric * (x.2 : MvPolynomial σ ℝ) = quadric * (y.2 : MvPolynomial σ ℝ) := by
      linear_combination h - hmem
    exact Prod.ext (Subtype.ext hmem) (Subtype.ext (mul_left_cancel₀ quadric_ne_zero h2))
  · rintro ⟨z, hz⟩
    obtain ⟨h, R, hh, hR, hzeq⟩ := exists_harmonic_add_quadric_mul d hz
    exact ⟨(⟨h, hh⟩, ⟨R, hR⟩), Subtype.ext hzeq.symm⟩

/-- **Trace splitting:** `tr(A | P_{d+2}) = tr(A | H_{d+2}) + tr(A | P_d)` for orthogonal `A`. -/
theorem trace_substHom_add [Nonempty σ] (hA : A.transpose * A = 1) (d : ℕ) :
    LinearMap.trace ℝ _ (substHom A (d + 2)) =
      LinearMap.trace ℝ _ (substHarm A hA (d + 2)) + LinearMap.trace ℝ _ (substHom A d) := by
  have hint : ∀ x, substHom A (d + 2) (LinearEquiv.ofBijective _ (fischerSplit_bijective d) x) =
      LinearEquiv.ofBijective _ (fischerSplit_bijective d)
        (LinearMap.prodMap (substHarm A hA (d + 2)) (substHom A d) x) := by
    intro x
    apply Subtype.ext
    rw [LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply, substHom_apply,
      fischerSplit_apply, fischerSplit_apply, LinearMap.prodMap_apply, substHarm_apply,
      substHom_apply, map_add, map_mul, linSubst_quadric A hA]
  have h1 := trace_eq_of_intertwine' _ _ _ hint
  rw [h1]
  exact LinearMap.trace_prodMap' _ _

end Traces

end Fischer

end IndexTheory
