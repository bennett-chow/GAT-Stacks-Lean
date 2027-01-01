/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! # The Gram inequality of a product slice chart

Let `B` be a symmetric positive semidefinite bilinear form on `V` with
`dim V = |ι| + |κ|`, and let `c : ι → V`, `d : κ → V`, `u : ι → V` satisfy
`B(u_i, c_j) = δ_ij` and `B(u_i, d_l) = 0`. (In the application `c`, `d` are the partial
derivatives of a chart `Ψ(b, v)` with `y(Ψ(b, v)) = b`, and `u` are the gradients of `y`.)
Then `det B(d, d) ≤ det B(u, u) · det B(w, w)` with `w = (c, d)`
(`gram_det_le_mul_of_dual`); it is an equality when `w` is a basis. Proof: if `w` is
dependent, a dependency has no `c` part (pair with `u_i`), so `d` is dependent and
`det B(d, d) = 0`. If `w` is a basis, write `u_i = Σ α_im w_m`; the matrix
`A = (α; 0 | 1)` satisfies `A · B(w, w) = (1, 0; *, B(d, d))` and `B(u, u) = α₁₁ᵀ`.
-/

set_option autoImplicit false
noncomputable section
open Module Matrix

namespace RicciFlow.Analysis.Manifold.Coarea.ProductSliceGen

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem bilin_sum_right (B : V →L[ℝ] V →L[ℝ] ℝ) {μ : Type*} [Fintype μ] (x : V)
    (β : μ → ℝ) (b : μ → V) : B x (∑ m, β m • b m) = ∑ m, β m * B x (b m) := by
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem bilin_sum_left (B : V →L[ℝ] V →L[ℝ] ℝ) {μ : Type*} [Fintype μ] (z : V)
    (β : μ → ℝ) (b : μ → V) : B (∑ m, β m • b m) z = ∑ m, β m * B (b m) z := by
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- The Gram matrix of a family for a symmetric positive semidefinite form is positive
semidefinite. -/
private theorem gram_posSemidef (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hnn : ∀ x, 0 ≤ B x x) {μ : Type*} [Finite μ] (b : μ → V) :
    (Matrix.of fun i j => B (b i) (b j)).PosSemidef := by
  have := Fintype.ofFinite μ
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine IsHermitian.ext fun i j => ?_
    simp only [Matrix.of_apply, star_trivial]
    exact hsymm _ _
  · have e : star x ⬝ᵥ ((Matrix.of fun i j => B (b i) (b j)) *ᵥ x) =
        B (∑ i, x i • b i) (∑ j, x j • b j) := by
      rw [bilin_sum_left]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        bilin_sum_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e]
    exact hnn _

/-- **The Gram inequality of a product slice chart.** -/
theorem gram_det_le_mul_of_dual [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymm : ∀ x y, B x y = B y x) (hnn : ∀ x, 0 ≤ B x x)
    (hdim : finrank ℝ V = Fintype.card ι + Fintype.card κ)
    (c u : ι → V) (d : κ → V) (huc : ∀ i j, B (u i) (c j) = if i = j then 1 else 0)
    (hud : ∀ i l, B (u i) (d l) = 0) :
    (Matrix.of fun l l' => B (d l) (d l')).det ≤
      (Matrix.of fun i j => B (u i) (u j)).det *
        (Matrix.of fun m m' => B (Sum.elim c d m) (Sum.elim c d m')).det := by
  set w : ι ⊕ κ → V := Sum.elim c d with hw_def
  have hδ : ∀ i m', B (u i) (w m') = if m' = Sum.inl i then 1 else 0 := by
    intro i m'
    rcases m' with j | l
    · simp only [hw_def, Sum.elim_inl, huc, Sum.inl.injEq, eq_comm]
    · simp only [hw_def, Sum.elim_inr, hud, reduceCtorEq, ite_false]
  by_cases hli : LinearIndependent ℝ w
  · let bw : Basis (ι ⊕ κ) ℝ V := basisOfLinearIndependentOfCardEqFinrank' w hli
      (by rw [Fintype.card_sum, hdim])
    have hbw : ⇑bw = w := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
    let α : ι → ι ⊕ κ → ℝ := fun i m => bw.repr (u i) m
    have hexp : ∀ i, u i = ∑ m, α i m • w m := by
      intro i
      conv_lhs => rw [← bw.sum_repr (u i)]
      rw [hbw]
    have hGu : ∀ i j, B (u i) (u j) = α j (Sum.inl i) := by
      intro i j
      conv_lhs => rw [hexp j]
      rw [bilin_sum_right]
      simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    let A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.of fun r m =>
      Sum.elim (fun i => α i m) (fun l => (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (Sum.inr l) m) r
    let G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.of fun m m' => B (w m) (w m')
    have hA21 : A.toBlocks₂₁ = 0 := by
      ext l j
      simp [A, Matrix.toBlocks₂₁, Matrix.one_apply]
    have hA22 : A.toBlocks₂₂ = 1 := by
      ext l l'
      simp [A, Matrix.toBlocks₂₂, Matrix.one_apply]
    have hdetA : A.det = (Matrix.of fun i j => B (u i) (u j)).det := by
      rw [← Matrix.fromBlocks_toBlocks A, hA21, hA22, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, mul_one, ← Matrix.det_transpose]
      congr 1
      ext i j
      simp [A, Matrix.toBlocks₁₁, hGu]
    have hrow1 : ∀ i m', (A * G) (Sum.inl i) m' = if m' = Sum.inl i then 1 else 0 := by
      intro i m'
      rw [Matrix.mul_apply, ← hδ, hexp i, bilin_sum_left]
      rfl
    have hrow2 : ∀ l m', (A * G) (Sum.inr l) m' = G (Sum.inr l) m' := by
      intro l m'
      rw [Matrix.mul_apply]
      change ∑ m, (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (Sum.inr l) m * G m m' = _
      rw [← Matrix.mul_apply, Matrix.one_mul]
    have h11 : (A * G).toBlocks₁₁ = 1 := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [Matrix.toBlocks₁₁, hrow1]
      · simp [Matrix.toBlocks₁₁, hrow1, h, Ne.symm h]
    have h12 : (A * G).toBlocks₁₂ = 0 := by
      ext i l
      simp [Matrix.toBlocks₁₂, hrow1]
    have h22 : (A * G).toBlocks₂₂ = Matrix.of fun l l' => B (d l) (d l') := by
      ext l l'
      change (A * G) (Sum.inr l) (Sum.inr l') = _
      rw [hrow2]
      simp [G, hw_def]
    have hdetAG : (A * G).det = (Matrix.of fun l l' => B (d l) (d l')).det := by
      rw [← Matrix.fromBlocks_toBlocks (A * G), h11, h12, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, one_mul, h22]
    rw [← hdetAG, Matrix.det_mul, hdetA]
  · obtain ⟨β, hβ, m, hm⟩ := Fintype.not_linearIndependent_iff.mp hli
    have hβl : ∀ i, β (Sum.inl i) = 0 := by
      intro i
      have h0 : B (u i) (∑ m, β m • w m) = 0 := by rw [hβ, map_zero]
      rw [bilin_sum_right] at h0
      simpa only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] using h0
    have hγ : (fun l => β (Sum.inr l)) ≠ 0 := by
      rcases m with i | l
      · exact absurd (hβl i) hm
      · exact fun h => hm (congrFun h l)
    have hsum : ∑ l, β (Sum.inr l) • d l = 0 := by
      rw [Fintype.sum_sum_type] at hβ
      simpa only [hβl, zero_smul, Finset.sum_const_zero, zero_add, hw_def, Sum.elim_inr]
        using hβ
    have hdet0 : (Matrix.of fun l l' => B (d l) (d l')).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hγ, ?_⟩
      ext l
      have h := bilin_sum_right B (d l) (fun l => β (Sum.inr l)) d
      rw [hsum, map_zero] at h
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      calc ∑ l', B (d l) (d l') * β (Sum.inr l')
          = ∑ l', β (Sum.inr l') * B (d l) (d l') :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ = 0 := h.symm
    rw [hdet0]
    exact mul_nonneg (gram_posSemidef B hsymm hnn u).det_nonneg
      (gram_posSemidef B hsymm hnn w).det_nonneg

/-- **The Gram inequality of a product slice chart, square-root form.** With the hypotheses of
`gram_det_le_mul_of_dual`, `√det B(d, d) ≤ √det B(u, u) · √det B(w, w)`. -/
theorem sqrt_gram_det_le_mul_of_dual [FiniteDimensional ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymm : ∀ x y, B x y = B y x) (hnn : ∀ x, 0 ≤ B x x)
    (hdim : finrank ℝ V = Fintype.card ι + Fintype.card κ)
    (c u : ι → V) (d : κ → V) (huc : ∀ i j, B (u i) (c j) = if i = j then 1 else 0)
    (hud : ∀ i l, B (u i) (d l) = 0) :
    Real.sqrt (Matrix.of fun l l' => B (d l) (d l')).det ≤
      Real.sqrt (Matrix.of fun i j => B (u i) (u j)).det *
        Real.sqrt (Matrix.of fun m m' => B (Sum.elim c d m) (Sum.elim c d m')).det := by
  rw [← Real.sqrt_mul (gram_posSemidef B hsymm hnn u).det_nonneg]
  exact Real.sqrt_le_sqrt (gram_det_le_mul_of_dual B hsymm hnn hdim c u d huc hud)

end RicciFlow.Analysis.Manifold.Coarea.ProductSliceGen
