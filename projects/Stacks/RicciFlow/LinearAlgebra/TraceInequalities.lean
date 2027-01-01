/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Matrix.Order

/-! # Two trace inequalities for real matrices

Both results are pointwise linear algebra that recur in maximum-principle and Bochner arguments.

**The trace bound.** Let `A = (Aᵢⱼ)` be a real `n × n` matrix with trace `t = Σᵢ Aᵢᵢ` and squared
Frobenius norm `|A|² = Σᵢⱼ Aᵢⱼ²`. Put `a = t / n`. Then
`n · |A - a·I|² = n · |A|² - t²`, so `t² ≤ n · |A|²`, with equality exactly when `A = (t/n)·I`.
Applied to the Hessian `A = ∇²u` in an orthonormal frame, where `t = Δu`, this is the inequality
`|∇²u|² ≥ (Δu)² / n` used in the Bochner formula, in the Cheng–Yau and Li–Yau gradient estimates,
and in Lichnerowicz's eigenvalue bound with Obata's equality case `∇²u = (Δu/n) g`
(DG Stacks, `harmonic-functions/bochner.html#trace-bound`). For `n = 0` every statement is
trivially true, so no hypothesis `0 < n` is needed.

**The sign of a trace at a maximum.** If `A` is positive semidefinite and `K` is negative
semidefinite, then `tr(A K) ≤ 0`. Writing `A = Bᵀ B`, we get `tr(A K) = tr(B K Bᵀ)`, and `B K Bᵀ` is
negative semidefinite. With `A = G⁻¹` for a positive definite metric `G = (gᵢⱼ)` and `K` the
coordinate Hessian `(∂ᵢ∂ⱼu)` at a spatial maximum, this says `gⁱʲ ∂ᵢ∂ⱼu ≤ 0`
(DG Stacks, `mean-curvature-flow/heat-balls/maximum.html#hessian`).
-/

open Matrix
open scoped MatrixOrder

namespace RicciFlow.LinearAlgebra.TraceInequalities

section TraceBound

variable {n : ℕ}

/-- One row of `A - a·I`: the squared entries of row `i` add up to the squared entries of row `i`
of `A`, minus `2 a Aᵢᵢ`, plus `a²`. -/
private lemma row_sum_sq_sub_smul_one (A : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (i : Fin n) :
    ∑ j, (A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 =
      ∑ j, A i j ^ 2 - 2 * a * A i i + a ^ 2 := by
  have h : ∀ j, (A - a • (1 : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 =
      A i j ^ 2 + (if i = j then a ^ 2 - 2 * a * A i j else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- **Trace identity.** For a real `n × n` matrix `A` with trace `t` and `a = t / n`,
`n · Σᵢⱼ (A - a·I)ᵢⱼ² = n · Σᵢⱼ Aᵢⱼ² - t²`.
The left side is `n` times the squared Frobenius norm of the trace-free part of `A`, so it is
nonnegative; this is where both the trace bound and its equality case come from.
For `n = 0` both sides vanish. -/
theorem card_mul_sum_sq_traceless (A : Matrix (Fin n) (Fin n) ℝ) :
    (n : ℝ) * ∑ i, ∑ j, (A - (A.trace / n) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 =
      n * ∑ i, ∑ j, A i j ^ 2 - A.trace ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.trace]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp_rw [row_sum_sq_sub_smul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ht : ∑ i, A i i = A.trace := rfl
  rw [ht]
  field_simp
  ring

/-- **Trace bound.** For a real `n × n` matrix `A`, `(tr A)² ≤ n · Σᵢⱼ Aᵢⱼ²`.
For the Hessian of `u` in an orthonormal frame this is `(Δu)² ≤ n |∇²u|²`.
No hypothesis on `n` or on symmetry of `A` is needed. -/
theorem trace_sq_le_card_mul_sum_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ^ 2 ≤ (n : ℝ) * ∑ i, ∑ j, A i j ^ 2 := by
  have h := card_mul_sum_sq_traceless A
  have h0 : 0 ≤ (n : ℝ) *
      ∑ i, ∑ j, (A - (A.trace / n) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 := by
    positivity
  linarith

/-- **Trace bound, Hessian form.** For a real `n × n` matrix `A`, `(tr A)² / n ≤ Σᵢⱼ Aᵢⱼ²`,
i.e. `|∇²u|² ≥ (Δu)² / n`. For `n = 0` the left side is `0 / 0 = 0` in Lean. -/
theorem trace_sq_div_card_le_sum_sq (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ^ 2 / n ≤ ∑ i, ∑ j, A i j ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [div_le_iff₀' (by positivity)]
  exact trace_sq_le_card_mul_sum_sq A

/-- **Equality in the trace bound.** `(tr A)² = n · Σᵢⱼ Aᵢⱼ²` exactly when `A` is the scalar
matrix `(tr A / n)·I`. For the Hessian this is the rigidity statement `∇²u = (Δu/n) g` used in
Obata's theorem. For `n = 0` both sides hold, since there is only one `0 × 0` matrix. -/
theorem trace_sq_eq_card_mul_sum_sq_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    A.trace ^ 2 = (n : ℝ) * ∑ i, ∑ j, A i j ^ 2 ↔
      A = (A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_true (by simp [Matrix.trace]) (Subsingleton.elim _ _)
  set B := A - (A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) with hB
  have h := card_mul_sum_sq_traceless A
  rw [← hB] at h
  have hn' : (0 : ℝ) < n := by positivity
  have hsq : ∀ i, 0 ≤ ∑ j, B i j ^ 2 := fun i => by positivity
  calc A.trace ^ 2 = (n : ℝ) * ∑ i, ∑ j, A i j ^ 2
        ↔ (n : ℝ) * ∑ i, ∑ j, B i j ^ 2 = 0 := by constructor <;> intro <;> linarith
    _ ↔ ∑ i, ∑ j, B i j ^ 2 = 0 := by simp [hn'.ne']
    _ ↔ ∀ i j, B i j = 0 := by
        rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hsq i]
        refine forall_congr' fun i => ?_
        rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity]
        simp
    _ ↔ B = 0 := by rw [← Matrix.ext_iff]; rfl
    _ ↔ A = (A.trace / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := sub_eq_zero

end TraceBound

section Sign

variable {ι : Type*} [Fintype ι]

/-- **Trace of a positive times a negative semidefinite matrix.** If `A` is positive
semidefinite and `K` is negative semidefinite (`-K` positive semidefinite), then
`tr(A K) ≤ 0`. Write `A = Bᵀ B` (positivity of `A`); then `tr(A K) = tr(B K Bᵀ)` and
`B (-K) Bᵀ` is positive semidefinite (negativity of `K`), so its trace is nonnegative. -/
theorem trace_mul_nonpos_of_posSemidef {A K : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hK : (-K).PosSemidef) : (A * K).trace ≤ 0 := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have h := (hK.mul_mul_conjTranspose_same B).trace_nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg] at h
  linarith

variable [DecidableEq ι]

/-- **Trace against an inverse metric.** If `G` is positive definite (a metric `gᵢⱼ`) and `K` is
negative semidefinite, then `tr(G⁻¹ K) = gⁱʲ Kⱼᵢ ≤ 0`. Positive definiteness of `G` makes `G⁻¹`
positive definite, and the previous theorem applies. -/
theorem trace_inv_mul_nonpos {G K : Matrix ι ι ℝ}
    (hG : G.PosDef) (hK : (-K).PosSemidef) : (G⁻¹ * K).trace ≤ 0 :=
  trace_mul_nonpos_of_posSemidef hG.inv.posSemidef hK

/-- **Laplacian at a maximum, coordinate form.** If `G = (gᵢⱼ)` is positive definite and the
matrix `H = (Hᵢⱼ)` is negative semidefinite (for instance the coordinate Hessian `∂ᵢ∂ⱼu` at an
interior maximum of `u`), then `Σᵢⱼ gⁱʲ Hᵢⱼ ≤ 0`, where `gⁱʲ = (G⁻¹)ᵢⱼ`. Negative
semidefiniteness of `H` also gives its symmetry, which turns `tr(G⁻¹ H) = Σᵢⱼ gⁱʲ Hⱼᵢ` into this
double sum. -/
theorem sum_inv_mul_nonpos {G H : Matrix ι ι ℝ}
    (hG : G.PosDef) (hH : (-H).PosSemidef) : ∑ i, ∑ j, G⁻¹ i j * H i j ≤ 0 := by
  have hsymm : H.IsHermitian := by simpa using hH.isHermitian.neg
  have h := trace_inv_mul_nonpos hG hH
  have ht : (G⁻¹ * H).trace = ∑ i, ∑ j, G⁻¹ i j * H i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hsymm.apply i j]
    simp
  rwa [ht] at h

end Sign

end RicciFlow.LinearAlgebra.TraceInequalities
