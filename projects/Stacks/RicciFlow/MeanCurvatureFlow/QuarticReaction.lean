/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import RicciFlow.MeanCurvatureFlow.LiLi

/-!
# The quartic reaction term in the evolution of `|A|²`

Let `A₁, …, A_k` be real `n × n` matrices. Write `⟨X, Y⟩ = tr (Xᵀ Y)` for the Frobenius inner
product, `|X|² = tr (Xᵀ X)` for the squared Frobenius norm and `[X, Y] = X Y - Y X` for the
commutator. Set
`S = ∑_α |A_α|²` (`normSqSum`) and `Q = ∑_{α,β} (⟨A_α, A_β⟩² + |[A_α, A_β]|²)` (`reaction`).
For mean curvature flow of an `n`-dimensional submanifold with `k`-dimensional normal bundle,
the `A_α` are the components of the second fundamental form in an orthonormal normal frame,
`S = |A|²`, and the evolution equation reads `(∂ₜ - Δ)|A|² = -2|∇A|² + 2Q`. Source: the
Differential Geometry Stacks pages `mean-curvature-flow/curvature/sum`, `…/commutator` and
`…/evolution`.

## Results

* `two_mul_reaction_le`: for symmetric `A_α`, `2Q ≤ 3S²`. This is the Li–Li inequality
  (`RicciFlow.MeanCurvatureFlow.LiLi.li_li`), and gives `(∂ₜ - Δ)|A|² ≤ -2|∇A|² + 3|A|⁴`.
* `reaction_codim_one`: in codimension one (`k = 1`), `Q = S²`.
* `reaction_curve`: for curves (`n = 1`, all `A_α` are `1 × 1`), `Q = S²`.
* `reaction_le_of_commute`: for any pairwise commuting family, `Q ≤ S²`. The commutator terms
  vanish and Cauchy–Schwarz gives `⟨A_α, A_β⟩² ≤ |A_α|² |A_β|²`. So in the two cases above the
  constant `3` improves to `2`: `(∂ₜ - Δ)|A|² ≤ -2|∇A|² + 2|A|⁴`.
* `sq_normSqSum_le_card_mul_reaction`: always `S² ≤ k Q`, from the diagonal terms
  `|A_α|⁴` and Cauchy–Schwarz in the index `α`.

The constant `3/2` in `Q ≤ (3/2) S²` cannot be lowered to `1` in codimension at least two and
dimension at least two: the Pauli-type pair `diag(1, -1)`, `[[0, 1], [1, 0]]` has `S = 4` and
`Q = 24 = (3/2) S²` (see the checks file).
-/

open Matrix

namespace RicciFlow.MeanCurvatureFlow.QuarticReaction

variable {n : Type*} [Fintype n]

/-- The total squared norm `S = ∑_α |A_α|² = ∑_α tr (A_αᵀ A_α)` of a family of matrices. For the
second fundamental form in an orthonormal normal frame this is `|A|²`. It is nonnegative. -/
noncomputable def normSqSum {k : ℕ} (A : Fin k → Matrix n n ℝ) : ℝ :=
  ∑ α, trace ((A α)ᵀ * A α)

/-- The quartic reaction term `Q = ∑_{α,β} (⟨A_α, A_β⟩² + |[A_α, A_β]|²)` with the Frobenius
inner product `⟨X, Y⟩ = tr (Xᵀ Y)` and `[X, Y] = X Y - Y X`. Under mean curvature flow
`(∂ₜ - Δ)|A|² = -2|∇A|² + 2Q`. It is nonnegative. -/
noncomputable def reaction {k : ℕ} (A : Fin k → Matrix n n ℝ) : ℝ :=
  ∑ α, ∑ β, (trace ((A α)ᵀ * A β) ^ 2 +
    trace ((A α * A β - A β * A α)ᵀ * (A α * A β - A β * A α)))

/-- **General bound `2Q ≤ 3S²`.** For real symmetric `A_α`, twice the reaction term is at most
three times the square of the total squared norm. This is the Li–Li inequality `Q ≤ (3/2) S²`;
symmetry is used there. -/
theorem two_mul_reaction_le {k : ℕ} (A : Fin k → Matrix n n ℝ) (hA : ∀ α, (A α).IsSymm) :
    2 * reaction A ≤ 3 * normSqSum A ^ 2 := by
  have h := LiLi.li_li A hA
  unfold reaction normSqSum
  linarith

/-- **Codimension one: `Q = S²`.** With one matrix `A`, the commutator `[A, A]` is zero and
`Q = ⟨A, A⟩² = |A|⁴ = S²`. No symmetry is needed. -/
theorem reaction_codim_one (A : Fin 1 → Matrix n n ℝ) : reaction A = normSqSum A ^ 2 := by
  simp only [reaction, normSqSum, Fin.sum_univ_one, sub_self, transpose_zero, Matrix.mul_zero,
    trace_zero, add_zero]

/-- **Curves: `Q = S²`.** If the index type has one element, each `A_α` is a scalar `a_α`; the
commutators vanish and `⟨A_α, A_β⟩² = a_α² a_β²`, so `Q = (∑_α a_α²)² = S²`. -/
theorem reaction_curve [Unique n] {k : ℕ} (A : Fin k → Matrix n n ℝ) :
    reaction A = normSqSum A ^ 2 := by
  have hc : ∀ X Y : Matrix n n ℝ, X * Y - Y * X = 0 := by
    intro X Y
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.zero_apply]
    ring
  have ht : ∀ X Y : Matrix n n ℝ, trace (Xᵀ * Y) = X default default * Y default default := by
    intro X Y
    rw [LiLi.trace_transpose_mul_eq_sum]
    simp only [Fintype.sum_unique]
  simp only [reaction, normSqSum, hc, transpose_zero, Matrix.mul_zero, trace_zero, add_zero, ht]
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  ring

/-- **Commuting families: `Q ≤ S²`.** If the `A_α` commute pairwise, all commutator terms vanish
and the Cauchy–Schwarz inequality `⟨A_α, A_β⟩² ≤ |A_α|² |A_β|²` for the Frobenius inner product
gives `Q ≤ ∑_{α,β} |A_α|² |A_β|² = S²`. No symmetry is needed. -/
theorem reaction_le_of_commute {k : ℕ} (A : Fin k → Matrix n n ℝ)
    (hA : ∀ α β, Commute (A α) (A β)) : reaction A ≤ normSqSum A ^ 2 := by
  have hcs : ∀ X Y : Matrix n n ℝ, trace (Xᵀ * Y) ^ 2 ≤ trace (Xᵀ * X) * trace (Yᵀ * Y) := by
    intro X Y
    simp only [LiLi.trace_transpose_mul_eq_sum, ← Fintype.sum_prod_type', ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hc : ∀ α β, A α * A β - A β * A α = 0 := fun α β ↦ sub_eq_zero.mpr (hA α β).eq
  simp only [reaction, normSqSum, hc, transpose_zero, Matrix.mul_zero, trace_zero, add_zero]
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ hcs _ _

/-- **Lower bound `S² ≤ k Q`.** All terms of `Q` are nonnegative, so `Q ≥ ∑_α |A_α|⁴`, and
Cauchy–Schwarz in the index gives `S² = (∑_α |A_α|²)² ≤ k ∑_α |A_α|⁴`. -/
theorem sq_normSqSum_le_card_mul_reaction {k : ℕ} (A : Fin k → Matrix n n ℝ) :
    normSqSum A ^ 2 ≤ k * reaction A := by
  have hnn : ∀ α β, 0 ≤ trace ((A α)ᵀ * A β) ^ 2 +
      trace ((A α * A β - A β * A α)ᵀ * (A α * A β - A β * A α)) := fun α β ↦
    add_nonneg (sq_nonneg _) (LiLi.trace_transpose_mul_self_nonneg _)
  have hdiag : ∑ α, trace ((A α)ᵀ * A α) ^ 2 ≤ reaction A := by
    refine Finset.sum_le_sum fun α _ ↦ ?_
    calc trace ((A α)ᵀ * A α) ^ 2
        ≤ trace ((A α)ᵀ * A α) ^ 2 +
            trace ((A α * A α - A α * A α)ᵀ * (A α * A α - A α * A α)) :=
          le_add_of_nonneg_right (LiLi.trace_transpose_mul_self_nonneg _)
      _ ≤ _ := Finset.single_le_sum (fun β _ ↦ hnn α β) (Finset.mem_univ α)
  calc normSqSum A ^ 2
      ≤ (Finset.univ : Finset (Fin k)).card * ∑ α, trace ((A α)ᵀ * A α) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = k * ∑ α, trace ((A α)ᵀ * A α) ^ 2 := by rw [Finset.card_univ, Fintype.card_fin]
    _ ≤ k * reaction A := by gcongr

end RicciFlow.MeanCurvatureFlow.QuarticReaction
