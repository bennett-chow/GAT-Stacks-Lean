/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral comparison for a family of sections

The finite dimensional and integral estimates here use real matrices. We use
the elementwise norm for the Bochner integral on this finite dimensional space,
and the trace of the transpose times the matrix for squared Frobenius length.

The eigenbasis hypotheses in the contraction result and the scalar spectral
and energy inequalities in the comparison theorem are explicit inputs.
The differential geometry providing these inputs is in the written proof.
-/

namespace RicciFlow.Bamler

open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

open scoped Matrix.Norms.Elementwise

local instance matrixContinuousENorm : ContinuousENorm (Matrix ι ι ℝ) :=
  SeminormedAddGroup.toContinuousENorm

/-- Squared Frobenius length in coordinates, including rectangular matrices. -/
-- BEGIN READER frame_trace_square
theorem frame_trace_square {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (Aᵀ * A).trace = ∑ j, ∑ i, (A i j) ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, pow_two]
-- END READER frame_trace_square

/-- The pointwise inequality only needs a supporting matrix at the point in question. -/
-- BEGIN READER frame_projection_square
theorem frame_projection_square (L P B : Matrix ι ι ℝ) (s r : ℝ)
    (hp : Pᵀ * L = L) (hr : (Pᵀ * P).trace ≤ r) :
    2 * ((s • L) * B).trace ≤ r * s ^ 2 + (Bᵀ * (Lᵀ * L) * B).trace := by
  have sq : 0 ≤ ((s • P - L * B)ᵀ * (s • P - L * B)).trace := by
    rw [frame_trace_square]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cross : ((L * B)ᵀ * (s • P)).trace = ((s • P)ᵀ * (L * B)).trace := by
    rw [← trace_transpose ((L * B)ᵀ * (s • P)), transpose_mul, transpose_transpose]
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, cross, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc Pᵀ L B, hp, transpose_mul,
    Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Lᵀ, ← Matrix.mul_assoc Bᵀ] at sq
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul] at sq ⊢
  nlinarith only [sq, mul_le_mul_of_nonneg_right hr (sq_nonneg s)]
-- END READER frame_projection_square


/-- A symmetric matrix admits a supporting orthogonal projection of the required size. -/
-- BEGIN READER frame_support_of_rank
theorem frame_support_of_rank (L : Matrix ι ι ℝ) (h : L.IsHermitian) :
    ∃ P : Matrix ι ι ℝ, Pᵀ * L = L ∧ (Pᵀ * P).trace = (L.rank : ℝ) := by
  classical
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let d := h.eigenvalues
  let χ : ι → ℝ := fun i => if d i ≠ 0 then 1 else 0
  have hu : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using h.eigenvectorUnitary.property.1
  have hL : L = U * diagonal d * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, U, d, Function.comp_def] using
      h.spectral_theorem
  have proj : diagonal χ * diagonal d = diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hz : d i = 0 <;> simp [χ, hz]
  have idemp : diagonal χ * diagonal χ = diagonal χ := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hz : d i = 0 <;> simp [χ, hz]
  let P := U * diagonal χ * Uᵀ
  have hp : Pᵀ = P := by
    unfold P
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  refine ⟨P, ?_, ?_⟩
  · rw [hp, hL]
    unfold P
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hu, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal χ) (diagonal d), proj]
  · rw [hp]
    unfold P
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hu, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal χ) (diagonal χ), idemp]
    rw [trace_mul_comm, Matrix.mul_assoc, hu, Matrix.mul_one, trace_diagonal,
      h.rank_eq_card_non_zero_eigs]
    simp only [χ, d, Fintype.card_subtype]
    rw [← Finset.sum_filter (fun i => h.eigenvalues i ≠ 0) (fun _ => (1 : ℝ))]
    simp
-- END READER frame_support_of_rank


/-- A single scalar mode can carry at most the rank in squared matrix coefficients. -/
-- BEGIN READER frame_mode_bound
theorem frame_mode_bound [DecidableEq ι] {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (L : X → Matrix ι ι ℝ) (φ : X → ℝ) (r : ℝ)
    (hs : ∀ x, (L x).IsHermitian) (hrk : ∀ x, ((L x).rank : ℝ) ≤ r)
    (h₁ : Integrable (fun x => φ x ^ 2) ν)
    (h₂ : Integrable (fun x => (L x)ᵀ * L x) ν)
    (h₃ : Integrable (fun x => φ x • L x) ν)
    (hn : ∫ x, φ x ^ 2 ∂ν = 1)
    (hG : ∫ x, (L x)ᵀ * L x ∂ν = 1)
    (B : Matrix ι ι ℝ) (hB : ∫ x, φ x • L x ∂ν = B) :
    (Bᵀ * B).trace ≤ r := by
  let T := (traceLinearMap ι ℝ ℝ).comp (LinearMap.mulRight ℝ Bᵀ)
  let p := T.toContinuousLinearMap
  let q := (T.comp (LinearMap.mulLeft ℝ B)).toContinuousLinearMap
  have h := integral_mono ((p.integrable_comp h₃).const_mul 2)
    ((h₁.const_mul r).add (q.integrable_comp h₂)) (by
      intro x
      obtain ⟨P, hp, ht⟩ := frame_support_of_rank (L x) (hs x)
      have hr := ht.trans_le (hrk x)
      have hsq := frame_projection_square (L x) P Bᵀ (φ x) r hp hr
      rw [transpose_transpose] at hsq
      exact hsq)
  change (∫ x, 2 * p (φ x • L x) ∂ν) ≤
    ∫ x, (r * φ x ^ 2 + q ((L x)ᵀ * L x)) ∂ν at h
  erw [integral_const_mul, p.integral_comp_comm h₃, hB,
    integral_add (h₁.const_mul r) (q.integrable_comp h₂), integral_const_mul, hn,
    q.integral_comp_comm h₂, hG] at h
  change 2 * (B * Bᵀ).trace ≤ r * 1 + (B * 1 * Bᵀ).trace at h
  rw [Matrix.mul_one, trace_mul_comm B Bᵀ] at h
  linarith
-- END READER frame_mode_bound


/-- Independent orthogonal changes of the two frames preserve the squared length. -/
-- BEGIN READER frame_mixed_invariance
theorem frame_mixed_invariance [DecidableEq ι] (U V A : Matrix ι ι ℝ)
    (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) :
    ((Uᵀ * A * V)ᵀ * (Uᵀ * A * V)).trace = (Aᵀ * A).trace := by
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc,
    trace_mul_comm Vᵀ, Matrix.mul_assoc (Aᵀ * U), Matrix.mul_assoc (Uᵀ * A),
    hv, Matrix.mul_one, Matrix.mul_assoc Aᵀ, ← Matrix.mul_assoc U, hu, Matrix.one_mul]
-- END READER frame_mixed_invariance

/-- Entrywise formula in two possibly different eigenbases. -/
-- BEGIN READER frame_mixed_coefficient
theorem frame_mixed_coefficient [DecidableEq ι] (U V A B : Matrix ι ι ℝ)
    (a b : ι → ℝ) (ha : Uᵀ * A = diagonal a * Uᵀ) (hb : B * V = V * diagonal b)
    (i j : ι) :
    (Uᵀ * (A - B) * V) i j = (a i - b j) * (Uᵀ * V) i j := by
  rw [Matrix.mul_sub, Matrix.sub_mul, ha, Matrix.mul_assoc (diagonal a),
    Matrix.mul_assoc Uᵀ B, hb, ← Matrix.mul_assoc Uᵀ V,
    Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring
-- END READER frame_mixed_coefficient

/-- Scalar contraction on the two spectra suffices for matrix contraction. -/
-- BEGIN READER frame_spectral_contraction
theorem frame_spectral_contraction [DecidableEq ι] (U V A B C D : Matrix ι ι ℝ)
    (a b c d : ι → ℝ) (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1)
    (ha : Uᵀ * A = diagonal a * Uᵀ) (hb : B * V = V * diagonal b)
    (hc : Uᵀ * C = diagonal c * Uᵀ) (hd : D * V = V * diagonal d)
    (hf : ∀ i j, (c i - d j) ^ 2 ≤ (a i - b j) ^ 2) :
    ((C - D)ᵀ * (C - D)).trace ≤ ((A - B)ᵀ * (A - B)).trace := by
  rw [← frame_mixed_invariance U V (C - D) hu hv,
    ← frame_mixed_invariance U V (A - B) hu hv, frame_trace_square, frame_trace_square]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rw [frame_mixed_coefficient U V C D c d hc hd,
    frame_mixed_coefficient U V A B a b ha hb, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (hf i j) (sq_nonneg _)
-- END READER frame_spectral_contraction


/-- The first scalar modes can each remove at most their rank-weighted deficit. -/
-- BEGIN READER frame_spectral_sum
theorem frame_spectral_sum {α : Type*} (s : Finset α) (lam b : α → ℝ)
    (t r k Q : ℝ) (hle : ∀ j ∈ s, lam j ≤ t) (hb : ∀ j ∈ s, b j ≤ r)
    (h : t * k ≤ 2 * Q + ∑ j ∈ s, (t - lam j) * b j) :
    r * (∑ j ∈ s, lam j) + (k - r * s.card) * t ≤ 2 * Q := by
  have h₁ : ∑ j ∈ s, (t - lam j) * b j ≤ ∑ j ∈ s, (t - lam j) * r :=
    Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hb j hj) (sub_nonneg.mpr (hle j hj))
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h₁
  linarith
-- END READER frame_spectral_sum

/-- Pass scalar spectral deficit bounds to all entries of a normalized matrix field. -/
-- BEGIN READER frame_scalar_to_matrix
theorem frame_scalar_to_matrix [DecidableEq ι] {X α : Type*} [MeasurableSpace X]
    (ν : Measure X) (L : X → Matrix ι ι ℝ) (s : Finset α) (B : α → Matrix ι ι ℝ)
    (lam : α → ℝ) (t Q : ℝ) (E : Matrix ι ι ℝ)
    (h₂ : Integrable (fun x => (L x)ᵀ * L x) ν)
    (hi : ∀ i j, Integrable (fun x => (L x i j) ^ 2) ν)
    (hG : ∫ x, (L x)ᵀ * L x ∂ν = 1)
    (hE : (∑ j, ∑ i, E i j) ≤ 2 * Q)
    (h : ∀ i j, t * (∫ x, (L x i j) ^ 2 ∂ν) ≤
      E i j + ∑ a ∈ s, (t - lam a) * (B a i j) ^ 2) :
    t * Fintype.card ι ≤ 2 * Q + ∑ a ∈ s, (t - lam a) * ((B a)ᵀ * B a).trace := by
  let tr := (traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have mass : (∫ x, ((L x)ᵀ * L x).trace ∂ν) = (Fintype.card ι : ℝ) := by
    change (∫ x, tr ((L x)ᵀ * L x) ∂ν) = _
    erw [tr.integral_comp_comm h₂, hG]
    exact Matrix.trace_one
  have hsum (j : ι) : Integrable (fun x => ∑ i, (L x i j) ^ 2) ν :=
    integrable_finsetSum _ fun i _ => hi i j
  have entry (j : ι) : (∫ x, ∑ i, (L x i j) ^ 2 ∂ν) =
      ∑ i, (∫ x, (L x i j) ^ 2 ∂ν) := integral_finsetSum _ fun i _ => hi i j
  simp_rw [frame_trace_square] at mass ⊢
  rw [integral_finsetSum _ (fun j _ => hsum j)] at mass
  simp_rw [entry] at mass
  have swap : (∑ j, ∑ i, ∑ a ∈ s, (t - lam a) * (B a i j) ^ 2) =
      ∑ a ∈ s, (t - lam a) * ∑ j, ∑ i, (B a i j) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := s)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [← mass, Finset.mul_sum, ← swap]
  refine le_trans ?_ (add_le_add_left hE _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i j
-- END READER frame_scalar_to_matrix


/-- Combine the rank estimate with a spectral deficit estimate for the matrix field. -/
-- BEGIN READER frame_partial_comparison
theorem frame_partial_comparison [DecidableEq ι] {X α : Type*} [MeasurableSpace X]
    (ν : Measure X) (L : X → Matrix ι ι ℝ) (φ : α → X → ℝ)
    (s : Finset α) (B : α → Matrix ι ι ℝ) (lam : α → ℝ) (t r Q : ℝ)
    (hs : ∀ x, (L x).IsHermitian) (hrk : ∀ x, ((L x).rank : ℝ) ≤ r)
    (h₁ : ∀ j ∈ s, Integrable (fun x => φ j x ^ 2) ν)
    (h₂ : Integrable (fun x => (L x)ᵀ * L x) ν)
    (h₃ : ∀ j ∈ s, Integrable (fun x => φ j x • L x) ν)
    (hn : ∀ j ∈ s, ∫ x, φ j x ^ 2 ∂ν = 1)
    (hG : ∫ x, (L x)ᵀ * L x ∂ν = 1)
    (hB : ∀ j ∈ s, ∫ x, φ j x • L x ∂ν = B j)
    (hle : ∀ j ∈ s, lam j ≤ t)
    (E : Matrix ι ι ℝ) (hi : ∀ i j, Integrable (fun x => (L x i j) ^ 2) ν)
    (hE : (∑ j, ∑ i, E i j) ≤ 2 * Q)
    (h : ∀ i j, t * (∫ x, (L x i j) ^ 2 ∂ν) ≤
      E i j + ∑ a ∈ s, (t - lam a) * (B a i j) ^ 2) :
    r * (∑ j ∈ s, lam j) + (Fintype.card ι - r * s.card) * t ≤ 2 * Q := by
  have hd := frame_scalar_to_matrix ν L s B lam t Q E h₂ hi hG hE h
  refine frame_spectral_sum s lam (fun j => ((B j)ᵀ * B j).trace) t r _ Q hle ?_ hd
  exact fun j hj => frame_mode_bound ν L (φ j) r hs hrk (h₁ j hj) h₂ (h₃ j hj)
    (hn j hj) hG (B j) (hB j hj)
-- END READER frame_partial_comparison

/-- The individual comparison at index (r + 1)j. -/
-- BEGIN READER frame_index_comparison
theorem frame_index_comparison (r j t Q μ S : ℝ)
    (hr : 0 ≤ r) (hj : 0 < j) (hS : 0 ≤ S)
    (hl : r * S + ((r + 1) * j - r * j) * t ≤ 2 * Q)
    (hu : Q ≤ (r + 1) * j * μ) :
    t ≤ 2 * (r + 1) * μ := by
  apply le_of_mul_le_mul_left _ hj
  linarith only [hl, hu, mul_nonneg hr hS]
-- END READER frame_index_comparison

end RicciFlow.Bamler
