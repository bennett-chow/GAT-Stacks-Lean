/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Matrix algebra behind Allard rectifiability and the average projection

Source: Geometric Measure Theory, Chapter 11, §2, "Allard rectifiability and the average
projection" (`threetheorems/geometric-measure-theory/average-plane.html`, sections
`#signed`, `#vectors`, `#average-identity`, `#fan-lines`, `#constant-matrix`, `#statement`).

Throughout, an *orthogonal projection* is a real `n × n` matrix `P` with `Pᵀ = P` and
`P * P = P`; for an `m`-plane `S` the matrix `P_S` of orthogonal projection onto `S` is of
this kind, with trace `m`. This file proves the finite-dimensional algebra that the page
uses; the measure-theoretic steps (Radon–Nikodym, Lebesgue points, tangent varifolds) are
not proved here.

* `#vectors`: `vᵀ P v = |P v|²` and `0 ≤ vᵀ P v ≤ |v|²` for every vector `v`
  (`dotProduct_mulVec_eq_of_proj`, `dotProduct_mulVec_bounds_of_proj`).
* `#signed`: every entry satisfies `|P_ij| ≤ 1` (`abs_apply_le_one_of_proj`). For `|x| ≤ 1`
  the shifted number `b = (1 + x)/2` lies in `[0,1]` and `x = 2b − 1` (`signed_shift`). For a
  finite measure `μ` and measurable `g` with `|g| ≤ 1`, the linear identity
  `∫_E g dμ = 2 ∫_E (1 + g)/2 dμ − μ(E)` holds for every set `E`
  (`setIntegral_eq_two_mul_shift_sub`). The Radon–Nikodym step itself is not proved here.
* `#average-identity`: a convex combination `A = ∑ w_k P_k` of orthogonal projections of trace
  `m` is symmetric, has trace `m` and satisfies `0 ≤ vᵀ A v ≤ |v|²`
  (`average_proj_symm_trace_bounds`). This is the finite version of the averaging; the
  passage to the measure-theoretic average is not proved here.
* `#fan-lines`: with `lineProj θ` the projection onto the line at angle `θ`, the average of
  the lines at angles `α` and `−α` is `diag(cos² α, sin² α)`. It has trace one and
  determinant `cos² α sin² α`; for `0 < α < π/2` it has rank two and is not idempotent; at
  `α = 0` it is the projection `lineProj 0`.
* `#constant-matrix`, "Find the plane": if real numbers `λ_i ≤ 1` sum to `m` and at most `m`
  of them are nonzero, each is `0` or `1` (`eq_zero_or_eq_one_of_sum_eq_of_card_le`). Hence a
  symmetric real matrix with eigenvalues at most `1`, trace `m` and rank at most `m` satisfies
  `A * A = A` and has rank exactly `m` (`mul_self_eq_and_rank_eq_of_eigenvalues`): it is the
  orthogonal projection onto an `m`-plane. The lower bound `0 ≤ λ_i` used on the page is not
  needed; it follows. That the range of `A(p)` is at most `m`-dimensional (from the
  translation invariance of the tangent varifold) is not proved here.
-/

namespace RicciFlow.MeasureTheory.AverageProjectionAlgebra

open _root_.MeasureTheory Matrix Real

/-- For an orthogonal projection `P` (`Pᵀ = P`, `P * P = P`) and any vector `v`, the quadratic
form `vᵀ P v` equals the squared length `|P v|²`. Symmetry moves one factor of `P` across the
dot product and idempotence collapses `Pᵀ P` to `P`. -/
theorem dotProduct_mulVec_eq_of_proj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPt : Pᵀ = P) (hPP : P * P = P) (v : Fin n → ℝ) :
    v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
  have h1 : P *ᵥ v = v ᵥ* P := by rw [← vecMul_transpose, hPt]
  calc v ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ (P *ᵥ v)) := by rw [mulVec_mulVec, hPP]
    _ = (v ᵥ* P) ⬝ᵥ (P *ᵥ v) := dotProduct_mulVec _ _ _
    _ = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by rw [← h1]

/-- A real dot product of a vector with itself is nonnegative. -/
lemma dotProduct_self_nonneg' {n : ℕ} (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- For an orthogonal projection `P` and any vector `v`, `0 ≤ vᵀ P v ≤ |v|²`. The lower bound
is `vᵀ P v = |P v|²`. The upper bound applies the same identity to the complementary
projection `1 − P`, whose quadratic form is `|v|² − vᵀ P v`. -/
theorem dotProduct_mulVec_bounds_of_proj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPt : Pᵀ = P) (hPP : P * P = P) (v : Fin n → ℝ) :
    0 ≤ v ⬝ᵥ (P *ᵥ v) ∧ v ⬝ᵥ (P *ᵥ v) ≤ v ⬝ᵥ v := by
  have hQt : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hPt]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hPP, one_mul, mul_one, one_mul, sub_self, sub_zero]
  have hQ := dotProduct_mulVec_eq_of_proj hQt hQQ v
  have hQv : v ⬝ᵥ ((1 - P) *ᵥ v) = v ⬝ᵥ v - v ⬝ᵥ (P *ᵥ v) := by
    rw [sub_mulVec, one_mulVec, dotProduct_sub]
  constructor
  · rw [dotProduct_mulVec_eq_of_proj hPt hPP v]
    exact dotProduct_self_nonneg' _
  · have := dotProduct_self_nonneg' ((1 - P) *ᵥ v)
    linarith

/-- Every entry of an orthogonal projection has absolute value at most one. The diagonal entry
`P_jj` is the quadratic form at the coordinate vector `e_j`, so `P_jj ≤ 1`; by symmetry and
idempotence `P_jj = ∑_k P_kj²`, which bounds `P_ij²`. Symmetry is needed: the idempotent
`!![1, 2; 0, 0]` has an entry `2`. -/
theorem abs_apply_le_one_of_proj {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hPt : Pᵀ = P) (hPP : P * P = P) (i j : Fin n) : |P i j| ≤ 1 := by
  have hjj : P j j ≤ 1 := by
    have h := (dotProduct_mulVec_bounds_of_proj hPt hPP (Pi.single j 1)).2
    simpa [mulVec_single_one, single_dotProduct] using h
  have hsum : P j j = ∑ k, P k j ^ 2 := by
    have h := congrFun (congrFun hPP j) j
    rw [mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs : P j k = P k j := by
      simpa [transpose_apply] using congrFun (congrFun hPt k) j
    rw [hs, sq]
  have hle : P i j ^ 2 ≤ ∑ k, P k j ^ 2 :=
    Finset.single_le_sum (f := fun k => P k j ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [← sq_le_one_iff_abs_le_one]
  linarith

/-- The signed-entry trick, scalar form: for `|x| ≤ 1` the shifted number `b = (1 + x)/2`
lies in `[0,1]` and recovers `x` as `x = 2b − 1`. -/
theorem signed_shift {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ (1 + x) / 2 ∧ (1 + x) / 2 ≤ 1 ∧ x = 2 * ((1 + x) / 2) - 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  exact ⟨by linarith, by linarith, by ring⟩

/-- The signed-entry trick, integrated form: for a finite measure `μ`, a measurable `g` with
`|g| ≤ 1` and any set `E`, `∫_E g dμ = 2 ∫_E (1 + g)/2 dμ − μ(E)`. Finiteness of `μ` and the
bound make `g` integrable; the identity is linearity of the integral with
`∫_E 1 dμ = μ(E)`. This is only the linear identity `B_ij(E) = 2η(E) − μ(E)` of the page;
the Radon–Nikodym step is not proved here. -/
theorem setIntegral_eq_two_mul_shift_sub {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : Measurable g) (hg1 : ∀ a, |g a| ≤ 1) (E : Set α) :
    (∫ a in E, g a ∂μ) = 2 * (∫ a in E, (1 + g a) / 2 ∂μ) - (μ E).toReal := by
  have hgi : Integrable g (μ.restrict E) :=
    Integrable.of_bound hg.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a => by simpa [Real.norm_eq_abs] using hg1 a)
  rw [integral_div, integral_add (integrable_const 1) hgi, setIntegral_const, measureReal_def]
  simp only [smul_eq_mul, mul_one]
  ring

/-- Averaging preserves "symmetric, trace `m`, `0 ≤ A ≤ I`". If weights `w_k ≥ 0` sum to one
and each `P_k` is an orthogonal projection of trace `m`, then `A = ∑ w_k P_k` is symmetric,
has trace `m`, and `0 ≤ vᵀ A v ≤ |v|²` for every `v`. The trace uses `∑ w_k = 1`; the two
bounds use `w_k ≥ 0` and `∑ w_k = 1` with the bounds for each `P_k`. -/
theorem average_proj_symm_trace_bounds {n m : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (P : ι → Matrix (Fin n) (Fin n) ℝ) (hw : ∀ k, 0 ≤ w k) (hw1 : (∑ k, w k) = 1)
    (hPt : ∀ k, (P k)ᵀ = P k) (hPP : ∀ k, P k * P k = P k) (htr : ∀ k, (P k).trace = m) :
    (∑ k, w k • P k)ᵀ = (∑ k, w k • P k) ∧ (∑ k, w k • P k).trace = m ∧
      ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ ((∑ k, w k • P k) *ᵥ v) ∧
        v ⬝ᵥ ((∑ k, w k • P k) *ᵥ v) ≤ v ⬝ᵥ v := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [transpose_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [transpose_smul, hPt k]
  · rw [trace_sum]
    simp only [trace_smul, htr, smul_eq_mul]
    rw [← Finset.sum_mul, hw1, one_mul]
  · have hq : v ⬝ᵥ ((∑ k, w k • P k) *ᵥ v) = ∑ k, w k * (v ⬝ᵥ (P k *ᵥ v)) := by
      rw [sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hq]
    constructor
    · exact Finset.sum_nonneg fun k _ =>
        mul_nonneg (hw k) (dotProduct_mulVec_bounds_of_proj (hPt k) (hPP k) v).1
    · calc (∑ k, w k * (v ⬝ᵥ (P k *ᵥ v))) ≤ ∑ k, w k * (v ⬝ᵥ v) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (dotProduct_mulVec_bounds_of_proj (hPt k) (hPP k) v).2 (hw k)
        _ = v ⬝ᵥ v := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The matrix `u uᵀ` of orthogonal projection of `ℝ²` onto the line spanned by the unit
vector `u = (cos θ, sin θ)` at angle `θ` to the horizontal. -/
noncomputable def lineProj (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos θ ^ 2, cos θ * sin θ; cos θ * sin θ, sin θ ^ 2]

/-- `lineProj θ` is an orthogonal projection: it is symmetric, and it is idempotent because
`cos² θ + sin² θ = 1`. -/
theorem lineProj_transpose_and_mul_self (θ : ℝ) :
    (lineProj θ)ᵀ = lineProj θ ∧ lineProj θ * lineProj θ = lineProj θ := by
  have h := sin_sq_add_cos_sq θ
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lineProj]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [lineProj, mul_apply, Fin.sum_univ_two]
    · linear_combination cos θ ^ 2 * h
    · linear_combination cos θ * sin θ * h
    · linear_combination cos θ * sin θ * h
    · linear_combination sin θ ^ 2 * h

/-- Fan lines: the average of the projections onto the lines at angles `α` and `−α` is
`diag(cos² α, sin² α)`; the off-diagonal entries `± cos α sin α` cancel. -/
theorem fanAverage_eq (α : ℝ) :
    (1 / 2 : ℝ) • (lineProj α + lineProj (-α)) = !![cos α ^ 2, 0; 0, sin α ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lineProj, cos_neg, sin_neg] <;> ring

/-- The fan-lines average has trace `cos² α + sin² α = 1`. -/
theorem fanAverage_trace (α : ℝ) :
    ((1 / 2 : ℝ) • (lineProj α + lineProj (-α))).trace = 1 := by
  rw [fanAverage_eq, trace_fin_two_of]
  exact cos_sq_add_sin_sq α

/-- The fan-lines average has determinant `cos² α · sin² α`. -/
theorem fanAverage_det (α : ℝ) :
    ((1 / 2 : ℝ) • (lineProj α + lineProj (-α))).det = cos α ^ 2 * sin α ^ 2 := by
  rw [fanAverage_eq, det_fin_two_of]
  ring

/-- For `0 < α < π/2` the cosine and sine are both positive, so the product
`cos² α sin² α` is positive. -/
lemma cos_sq_mul_sin_sq_pos {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) :
    0 < cos α ^ 2 * sin α ^ 2 := by
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  positivity

/-- For `0 < α < π/2` the fan-lines average has rank two: its determinant
`cos² α sin² α` is positive, so it is invertible. Its trace is still one
(`fanAverage_trace`), so it is not the projection onto a line. -/
theorem fanAverage_rank_eq_two {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) :
    ((1 / 2 : ℝ) • (lineProj α + lineProj (-α))).rank = 2 := by
  have hdet : ((1 / 2 : ℝ) • (lineProj α + lineProj (-α))).det ≠ 0 := by
    rw [fanAverage_det]
    exact (cos_sq_mul_sin_sq_pos h0 h1).ne'
  rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)),
    Fintype.card_fin]

/-- For `0 < α < π/2` the fan-lines average is not idempotent: equality of the top-left
entries would give `cos⁴ α = cos² α`, hence `cos² α sin² α = 0`. -/
theorem fanAverage_mul_self_ne {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) :
    (1 / 2 : ℝ) • (lineProj α + lineProj (-α)) * ((1 / 2 : ℝ) • (lineProj α + lineProj (-α))) ≠
      (1 / 2 : ℝ) • (lineProj α + lineProj (-α)) := by
  rw [fanAverage_eq]
  intro h
  have h00 : cos α ^ 2 * cos α ^ 2 = cos α ^ 2 := by
    simpa [mul_apply, Fin.sum_univ_two] using congrFun (congrFun h 0) 0
  have hz : cos α ^ 2 * sin α ^ 2 = 0 := by
    linear_combination (-1 : ℝ) * h00 + cos α ^ 2 * sin_sq_add_cos_sq α
  exact (cos_sq_mul_sin_sq_pos h0 h1).ne' hz

/-- At `α = 0` the two lines coincide and the fan-lines average is the projection
`lineProj 0 = diag(1, 0)`. -/
theorem fanAverage_zero : (1 / 2 : ℝ) • (lineProj 0 + lineProj (-0)) = lineProj 0 := by
  rw [neg_zero, ← two_smul ℝ (lineProj 0), smul_smul]
  norm_num

/-- Scalar core of "Find the plane": if real numbers `λ_i ≤ 1` sum to `m` and at most `m` of
them are nonzero, then each `λ_i` is `0` or `1`. On the set `S` of nonzero indices,
`∑_S (1 − λ_i) = |S| − m ≤ 0` while every term is `≥ 0` by `λ_i ≤ 1`, so every term vanishes.
No lower bound on `λ_i` is assumed. -/
theorem eq_zero_or_eq_one_of_sum_eq_of_card_le {n m : ℕ} {lam : Fin n → ℝ}
    (h1 : ∀ i, lam i ≤ 1) (hsum : (∑ i, lam i) = m)
    (hcard : (Finset.univ.filter fun i => lam i ≠ 0).card ≤ m) :
    ∀ i, lam i = 0 ∨ lam i = 1 := by
  set S := Finset.univ.filter fun i => lam i ≠ 0 with hS
  have hSsum : (∑ i ∈ S, lam i) = m := by
    rw [hS, Finset.sum_filter_ne_zero]
    exact hsum
  have hcardR : (S.card : ℝ) ≤ m := by exact_mod_cast hcard
  have hdiff : (∑ i ∈ S, (1 - lam i)) = S.card - m := by
    rw [Finset.sum_sub_distrib, hSsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnn : ∀ i ∈ S, 0 ≤ 1 - lam i := fun i _ => by linarith [h1 i]
  have hzero : (∑ i ∈ S, (1 - lam i)) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg hnn)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero
  intro i
  by_cases hi : lam i = 0
  · exact Or.inl hi
  · right
    have := hall i (by simp [hS, hi])
    linarith

/-- "Find the plane", matrix form. Let `A` be a real symmetric (Hermitian) matrix whose
eigenvalues are at most `1`, with trace `m` and rank at most `m`. Then `A * A = A` and
`rank A = m`, so `A` is the orthogonal projection onto an `m`-plane. The trace is the sum of
the eigenvalues and the rank is the number of nonzero eigenvalues, so the scalar core makes
every eigenvalue `0` or `1`; the spectral theorem `A = U D U*` then gives `A² = U D² U* = A`.
-/
theorem mul_self_eq_and_rank_eq_of_eigenvalues {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (h1 : ∀ i, hA.eigenvalues i ≤ 1) (htr : A.trace = m)
    (hrank : A.rank ≤ m) : A * A = A ∧ A.rank = m := by
  have hsum : (∑ i, hA.eigenvalues i) = m := by
    rw [← htr, hA.trace_eq_sum_eigenvalues]
    simp
  have hrk : A.rank = (Finset.univ.filter fun i => hA.eigenvalues i ≠ 0).card := by
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have h01 := eq_zero_or_eq_one_of_sum_eq_of_card_le h1 hsum (hrk ▸ hrank)
  constructor
  · have hD : diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
        diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
        (diagonal (RCLike.ofReal ∘ hA.eigenvalues) : Matrix (Fin n) (Fin n) ℝ) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      rcases h01 i with h | h <;> simp [h]
    rw [hA.spectral_theorem, ← map_mul, hD]
  · rw [hrk]
    have hS : (∑ i ∈ Finset.univ.filter fun i => hA.eigenvalues i ≠ 0, hA.eigenvalues i) =
        ((Finset.univ.filter fun i => hA.eigenvalues i ≠ 0).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases h01 i with h | h
      · exact absurd h (Finset.mem_filter.mp hi).2
      · exact h
    rw [Finset.sum_filter_ne_zero, hsum] at hS
    exact_mod_cast hS.symm

end RicciFlow.MeasureTheory.AverageProjectionAlgebra
