/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.LinearCombination

/-! # The Clifford trace identity in dimension four

Source: `gauge-theory/dirac-index/coefficient.html`, items `#traces`, `#trace`,
`#trace-example` and `#skew-trace`.

Let `C 0, C 1, C 2, C 3` be square complex matrices of size `N = card n` (the page's
`C₁, …, C₄`, the Clifford action of an oriented orthonormal coframe) satisfying the Clifford
relations

* `C i * C j = -(C j * C i)` for `i ≠ j` (anticommutation), and
* `C i * C i = -1`.

The grading is `Γ = -C₀C₁C₂C₃` (`grading`) and the supertrace is `Str T = tr(Γ T)`
(`supertrace`). From these two relations alone we prove:

* `trace_prod_eq_zero`: a nonempty ordered product of distinct generators has trace zero. For
  even length we conjugate by a generator in the product, for odd length by one outside it;
  either way `tr T = -tr T`.
* `grading_mul_self`: `Γ² = 1` (six interchanges and four squares give ten minus signs).
* `grading_mul_selfDual`: `Γ C₀C₁ = C₂C₃` (the page's `Γ C₁C₂ = C₃C₄`).
* `trace_examples`: `C₀C₁C₀C₂ = C₁C₂` and `C₀C₂C₁C₃ = Γ` (the page's item `#trace-example`).
* `supertrace_four`: `Str(C_a C_b C_c C_d) = -N ε_{abcd}`, where `levi` is the alternating
  symbol; with spinor rank `N = 4` this is the page's `Str_S(C_aC_bC_cC_d) = -4 ε_{abcd}`.
* `levi_perm`: on a permutation `σ` of `0, 1, 2, 3`, `levi` equals the sign of `σ`.
* `trace_mul_self_of_skew`: a scalar version of item `#skew-trace`. For a matrix `Ω` over a
  commutative ring with `Ωᵀ = -Ω` and zero diagonal, `tr(Ω Ω) = -2 ∑_{a<b} Ω_{ab}²`. The page
  states this for a matrix of two-forms with the wedge product; that version is not proved here.

The existence of matrices satisfying the hypotheses (four `4 × 4` complex matrices) is checked in
`checks/CliffordSupertraceChecks.lean`; it is not part of this module. Related Clifford relations
are proved in `RicciFlow.Gauge.CliffordFourTests` (#443, quaternion model) and in #475; neither
is imported here.
-/

namespace RicciFlow.Gauge.CliffordSupertrace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The grading `Γ = -C₁C₂C₃C₄` on spinors (page indices `1, …, 4` are `0, …, 3` here). -/
def grading (C : Fin 4 → Matrix n n ℂ) : Matrix n n ℂ := -(C 0 * C 1 * C 2 * C 3)

/-- The supertrace `Str T = tr(Γ T)`. -/
def supertrace (C : Fin 4 → Matrix n n ℂ) (T : Matrix n n ℂ) : ℂ :=
  Matrix.trace (grading C * T)

/-- The alternating symbol `ε_{abcd} = ∏_{i<j} sign(x_j - x_i)` for `x = (a, b, c, d)`: it is the
sign of the permutation `(a, b, c, d)` of `(0, 1, 2, 3)` (`levi_perm`), and `0` if an index
repeats. -/
def levi (a b c d : Fin 4) : ℤ :=
  let s : Fin 4 → Fin 4 → ℤ := fun x y => Int.sign ((y : ℤ) - x)
  s a b * s a c * s a d * s b c * s b d * s c d

/-! ### Moving one generator through a product -/

/-- If `j` does not occur in `l`, then `C j` anticommutes with each factor of
`P = (l.map C).prod`, so `C j * P = (-1)^(length l) • (P * C j)`. Uses only the
anticommutation relation. -/
theorem mul_prod_of_notMem (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (j : Fin 4) :
    ∀ l : List (Fin 4), j ∉ l →
      C j * (l.map C).prod = ((-1 : ℂ) ^ l.length) • ((l.map C).prod * C j)
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    rw [← mul_assoc, hanti j a h.1, neg_mul, mul_assoc, mul_prod_of_notMem C hanti j l h.2]
    simp [mul_assoc, mul_comm]

/-- If `j` occurs exactly once in `l` (`l` has no duplicates), then `C j` commutes with itself
and anticommutes with the other factors of `P = (l.map C).prod`, so
`C j * P = (-1)^(length l + 1) • (P * C j)`. Uses only the anticommutation relation. -/
theorem mul_prod_of_mem (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (j : Fin 4) :
    ∀ l : List (Fin 4), l.Nodup → j ∈ l →
      C j * (l.map C).prod = ((-1 : ℂ) ^ (l.length + 1)) • ((l.map C).prod * C j)
  | [], _, h => by simp at h
  | a :: l, hl, h => by
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    by_cases hja : j = a
    · subst hja
      conv_lhs => rw [mul_prod_of_notMem C hanti j l hl.1]
      simp [mul_assoc, mul_comm]
    · have hj : j ∈ l := by simpa [hja] using h
      rw [← mul_assoc, hanti j a hja, neg_mul, mul_assoc, mul_prod_of_mem C hanti j l hl.2 hj]
      simp [mul_assoc, pow_succ]

/-- If some generator anticommutes with `X` (`C j * X = -(X * C j)`), then `tr X = 0`.
Conjugation by `C j` preserves the trace (cyclicity and `C j * C j = -1`) but changes the sign
of `X`; so `tr X = -tr X`, and `2 ≠ 0` in `ℂ`. -/
theorem trace_eq_zero_of_mul_eq_neg (C : Fin 4 → Matrix n n ℂ) (hsq : ∀ i, C i * C i = -1)
    (j : Fin 4) (X : Matrix n n ℂ) (h : C j * X = -(X * C j)) : Matrix.trace X = 0 := by
  have h1 : Matrix.trace (C j * X * C j) = -Matrix.trace X := by
    rw [Matrix.trace_mul_cycle, hsq, neg_one_mul, Matrix.trace_neg]
  have h2 : Matrix.trace (C j * X * C j) = Matrix.trace X := by
    rw [h, neg_mul, mul_assoc, hsq, mul_neg, mul_one, neg_neg]
  have h3 : (2 : ℂ) * Matrix.trace X = 0 := by linear_combination h1 - h2
  exact (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-- **Traces of products of distinct generators** (item `#traces`). If `l` is a nonempty list of
distinct indices, the ordinary trace of `C l₁ * ⋯ * C lₖ` is zero. Here `k ≤ 4`. For even `k`
we use a generator in the product (`mul_prod_of_mem`); for odd `k`, which forces `k ≤ 3`, a
generator outside it (`mul_prod_of_notMem`). Both relations are used. -/
theorem trace_prod_eq_zero (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1)
    (l : List (Fin 4)) (hl : l.Nodup) (hne : l ≠ []) : Matrix.trace (l.map C).prod = 0 := by
  rcases Nat.even_or_odd l.length with he | ho
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil l hne
    refine trace_eq_zero_of_mul_eq_neg C hsq j _ ?_
    rw [mul_prod_of_mem C hanti j l hl hj, (he.add_one).neg_one_pow, neg_one_smul]
  · have : ∃ j, j ∉ l := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      have h4 : (Finset.univ : Finset (Fin 4)) ⊆ l.toFinset := fun x _ => by simpa using hc x
      have := Finset.card_le_card h4
      rw [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hl] at this
      have hlen : l.length ≤ 4 := by simpa using hl.length_le_card
      have : l.length = 4 := by omega
      rw [this] at ho
      exact (Nat.not_odd_iff_even.mpr (by decide)) ho
    obtain ⟨j, hj⟩ := this
    refine trace_eq_zero_of_mul_eq_neg C hsq j _ ?_
    rw [mul_prod_of_notMem C hanti j l hj, ho.neg_one_pow, neg_one_smul]

/-- **The skew trace identity, scalar version** (item `#skew-trace`). Let `Ω` be an `m × m`
matrix over a commutative ring `R` with `Ωᵀ = -Ω`, so `Ω b a = -Ω a b`, and with zero diagonal.
Then `tr(Ω Ω) = ∑_{a,b} Ω_{ab} Ω_{ba} = -2 ∑_{a<b} Ω_{ab}²`: the diagonal terms vanish, and
the terms with `b < a` repeat those with `a < b`. The zero-diagonal hypothesis is needed when
`2` is not invertible (see the checks file). The page's version for two-forms is not proved
here. -/
theorem trace_mul_self_of_skew {R : Type*} [CommRing R] {m : ℕ}
    (Ω : Matrix (Fin m) (Fin m) R) (hT : Matrix.transpose Ω = -Ω) (hd : ∀ a, Ω a a = 0) :
    Matrix.trace (Ω * Ω) = -2 * ∑ a, ∑ b ∈ Finset.Ioi a, Ω a b ^ 2 := by
  have hs : ∀ a b, Ω b a = -Ω a b := fun a b => by
    simpa using congrFun (congrFun hT a) b
  have hsplit : ∀ a, (∑ b, Ω a b * Ω b a) =
      -((∑ b ∈ Finset.Ioi a, Ω a b ^ 2) + ∑ b ∈ Finset.Iio a, Ω b a ^ 2) := fun a => by
    rw [← Finset.sum_compl_add_sum {a}, ← Finset.Ioi_disjUnion_Iio, Finset.sum_disjUnion,
      Finset.sum_singleton, hd, zero_mul, add_zero]
    rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun b _ => ?_
    · rw [hs a b]; ring
    · rw [hs b a]; ring
  have hcomm : (∑ a, ∑ b ∈ Finset.Iio a, Ω b a ^ 2) = ∑ a, ∑ b ∈ Finset.Ioi a, Ω a b ^ 2 :=
    Finset.sum_comm' fun x y => by simp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hsplit, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, hcomm]
  ring

/-! ### Normal form of words in the generators -/

omit [DecidableEq n] in
/-- Interchanging two distinct adjacent generators at the front of a word changes the sign. -/
theorem mul_mul_swap (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) {i j : Fin 4} (h : i ≠ j)
    (X : Matrix n n ℂ) : C i * (C j * X) = -(C j * (C i * X)) := by
  rw [← mul_assoc, hanti i j h, neg_mul, mul_assoc]

/-- A repeated generator at the front of a word cancels with a sign: `C i (C i X) = -X`. -/
theorem mul_mul_self (C : Fin 4 → Matrix n n ℂ) (hsq : ∀ i, C i * C i = -1) (i : Fin 4)
    (X : Matrix n n ℂ) : C i * (C i * X) = -X := by
  rw [← mul_assoc, hsq, neg_one_mul]

omit [DecidableEq n] in
/-- The six oriented interchange rules `C i C j = -C j C i` for `i > j`, alone and at the front of
a word. Used as a rewriting system that sorts a word into increasing order. -/
theorem sort_rules (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) :
    (C 1 * C 0 = -(C 0 * C 1) ∧ ∀ X, C 1 * (C 0 * X) = -(C 0 * (C 1 * X))) ∧
    (C 2 * C 0 = -(C 0 * C 2) ∧ ∀ X, C 2 * (C 0 * X) = -(C 0 * (C 2 * X))) ∧
    (C 3 * C 0 = -(C 0 * C 3) ∧ ∀ X, C 3 * (C 0 * X) = -(C 0 * (C 3 * X))) ∧
    (C 2 * C 1 = -(C 1 * C 2) ∧ ∀ X, C 2 * (C 1 * X) = -(C 1 * (C 2 * X))) ∧
    (C 3 * C 1 = -(C 1 * C 3) ∧ ∀ X, C 3 * (C 1 * X) = -(C 1 * (C 3 * X))) ∧
    (C 3 * C 2 = -(C 2 * C 3) ∧ ∀ X, C 3 * (C 2 * X) = -(C 2 * (C 3 * X))) := by
  refine ⟨⟨hanti _ _ ?_, mul_mul_swap C hanti ?_⟩, ⟨hanti _ _ ?_, mul_mul_swap C hanti ?_⟩,
    ⟨hanti _ _ ?_, mul_mul_swap C hanti ?_⟩, ⟨hanti _ _ ?_, mul_mul_swap C hanti ?_⟩,
    ⟨hanti _ _ ?_, mul_mul_swap C hanti ?_⟩, ⟨hanti _ _ ?_, mul_mul_swap C hanti ?_⟩⟩ <;> decide

/-- The fifteen increasing nonempty words in the generators have trace zero
(instances of `trace_prod_eq_zero`). -/
theorem trace_sorted_eq_zero (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1) :
    Matrix.trace (C 0) = 0 ∧ Matrix.trace (C 1) = 0 ∧ Matrix.trace (C 2) = 0 ∧
    Matrix.trace (C 3) = 0 ∧ Matrix.trace (C 0 * C 1) = 0 ∧ Matrix.trace (C 0 * C 2) = 0 ∧
    Matrix.trace (C 0 * C 3) = 0 ∧ Matrix.trace (C 1 * C 2) = 0 ∧
    Matrix.trace (C 1 * C 3) = 0 ∧ Matrix.trace (C 2 * C 3) = 0 ∧
    Matrix.trace (C 0 * (C 1 * C 2)) = 0 ∧ Matrix.trace (C 0 * (C 1 * C 3)) = 0 ∧
    Matrix.trace (C 0 * (C 2 * C 3)) = 0 ∧ Matrix.trace (C 1 * (C 2 * C 3)) = 0 ∧
    Matrix.trace (C 0 * (C 1 * (C 2 * C 3))) = 0 := by
  have z := fun l hl hne => trace_prod_eq_zero C hanti hsq l hl hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using z [0] (by decide) (by simp)
  · simpa using z [1] (by decide) (by simp)
  · simpa using z [2] (by decide) (by simp)
  · simpa using z [3] (by decide) (by simp)
  · simpa using z [0, 1] (by decide) (by simp)
  · simpa using z [0, 2] (by decide) (by simp)
  · simpa using z [0, 3] (by decide) (by simp)
  · simpa using z [1, 2] (by decide) (by simp)
  · simpa using z [1, 3] (by decide) (by simp)
  · simpa using z [2, 3] (by decide) (by simp)
  · simpa using z [0, 1, 2] (by decide) (by simp)
  · simpa using z [0, 1, 3] (by decide) (by simp)
  · simpa using z [0, 2, 3] (by decide) (by simp)
  · simpa using z [1, 2, 3] (by decide) (by simp)
  · simpa using z [0, 1, 2, 3] (by decide) (by simp)

/-! ### The grading and the four-generator supertrace -/

/-- **`Γ² = 1`** (item `#traces`): the ordered product `C₀C₁C₂C₃` squares to the identity,
because sorting `C₀C₁C₂C₃C₀C₁C₂C₃` takes six interchanges and the four squares give four more
minus signs. Uses both relations. -/
theorem grading_mul_self (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1) :
    grading C * grading C = 1 := by
  simp only [grading, mul_assoc, neg_mul, mul_neg, neg_neg, sort_rules C hanti, hsq,
    mul_mul_self C hsq]

/-- **Self-duality** (item `#traces`): `Γ C₀C₁ = C₂C₃`, the page's `Γ C₁C₂ = C₃C₄`.
So `C₀C₁ + C₂C₃ = (1 + Γ) C₀C₁`. Uses both relations. -/
theorem grading_mul_selfDual (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1) :
    grading C * (C 0 * C 1) = C 2 * C 3 := by
  simp only [grading, mul_assoc, neg_mul, mul_neg, neg_neg, sort_rules C hanti,
    mul_mul_self C hsq]

/-- **The worked examples** (item `#trace-example`, page indices shifted down by one):
`C₀C₁C₀C₂ = C₁C₂` (a repeated factor cancels with a sign) and `C₀C₂C₁C₃ = Γ`
(one interchange). Uses both relations. -/
theorem trace_examples (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1) :
    C 0 * C 1 * C 0 * C 2 = C 1 * C 2 ∧ C 0 * C 2 * C 1 * C 3 = grading C := by
  constructor <;>
    simp only [grading, mul_assoc, neg_mul, mul_neg, neg_neg, sort_rules C hanti,
      mul_mul_self C hsq]

/-- Every element of `Fin 4` is one of the four literals. -/
theorem fin_four_cases (b : Fin 4) : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by
  revert b; decide

/-- The case `a = 0` of `supertrace_four`: each of the 64 words `Γ C_0 C_b C_c C_d` is
sorted to `±` an increasing word, whose trace is `0` (`trace_sorted_eq_zero`) unless it is
empty, when it is `± tr 1 = ± card n`. -/
theorem supertrace_four_0 (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1)
    (b c d : Fin 4) : supertrace C (C 0 * C b * C c * C d) =
      -(Fintype.card n : ℂ) * (levi 0 b c d : ℂ) := by
  rcases fin_four_cases b with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases c with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases d with rfl | rfl | rfl | rfl <;>
    simp only [supertrace, grading, mul_assoc, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
      sort_rules C hanti, hsq, mul_mul_self C hsq, Matrix.trace_neg, Matrix.trace_one,
      trace_sorted_eq_zero C hanti hsq] <;>
    norm_num [levi, Int.sign_eq_one_of_pos]

/-- The case `a = 1` of `supertrace_four`: each of the 64 words `Γ C_1 C_b C_c C_d` is
sorted to `±` an increasing word, whose trace is `0` (`trace_sorted_eq_zero`) unless it is
empty, when it is `± tr 1 = ± card n`. -/
theorem supertrace_four_1 (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1)
    (b c d : Fin 4) : supertrace C (C 1 * C b * C c * C d) =
      -(Fintype.card n : ℂ) * (levi 1 b c d : ℂ) := by
  rcases fin_four_cases b with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases c with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases d with rfl | rfl | rfl | rfl <;>
    simp only [supertrace, grading, mul_assoc, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
      sort_rules C hanti, hsq, mul_mul_self C hsq, Matrix.trace_neg, Matrix.trace_one,
      trace_sorted_eq_zero C hanti hsq] <;>
    norm_num [levi, Int.sign_eq_one_of_pos]

/-- The case `a = 2` of `supertrace_four`: each of the 64 words `Γ C_2 C_b C_c C_d` is
sorted to `±` an increasing word, whose trace is `0` (`trace_sorted_eq_zero`) unless it is
empty, when it is `± tr 1 = ± card n`. -/
theorem supertrace_four_2 (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1)
    (b c d : Fin 4) : supertrace C (C 2 * C b * C c * C d) =
      -(Fintype.card n : ℂ) * (levi 2 b c d : ℂ) := by
  rcases fin_four_cases b with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases c with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases d with rfl | rfl | rfl | rfl <;>
    simp only [supertrace, grading, mul_assoc, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
      sort_rules C hanti, hsq, mul_mul_self C hsq, Matrix.trace_neg, Matrix.trace_one,
      trace_sorted_eq_zero C hanti hsq] <;>
    norm_num [levi, Int.sign_eq_one_of_pos]

/-- The case `a = 3` of `supertrace_four`: each of the 64 words `Γ C_3 C_b C_c C_d` is
sorted to `±` an increasing word, whose trace is `0` (`trace_sorted_eq_zero`) unless it is
empty, when it is `± tr 1 = ± card n`. -/
theorem supertrace_four_3 (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1)
    (b c d : Fin 4) : supertrace C (C 3 * C b * C c * C d) =
      -(Fintype.card n : ℂ) * (levi 3 b c d : ℂ) := by
  rcases fin_four_cases b with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases c with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases d with rfl | rfl | rfl | rfl <;>
    simp only [supertrace, grading, mul_assoc, neg_mul, mul_neg, neg_neg, one_mul, mul_one,
      sort_rules C hanti, hsq, mul_mul_self C hsq, Matrix.trace_neg, Matrix.trace_one,
      trace_sorted_eq_zero C hanti hsq] <;>
    norm_num [levi, Int.sign_eq_one_of_pos]

/-- **The four-generator supertrace** (item `#trace`): for generators of size `N = card n`
satisfying both Clifford relations, `Str(C_a C_b C_c C_d) = -N ε_{abcd}`, with `ε = levi`.
A repeated index gives `0`; for spinors (`N = 4`) this is the page's `-4 ε_{abcd}`.
Proof: case analysis on `a` (`supertrace_four_0`, …, `supertrace_four_3`). -/
theorem supertrace_four (C : Fin 4 → Matrix n n ℂ)
    (hanti : ∀ i j, i ≠ j → C i * C j = -(C j * C i)) (hsq : ∀ i, C i * C i = -1)
    (a b c d : Fin 4) : supertrace C (C a * C b * C c * C d) =
      -(Fintype.card n : ℂ) * (levi a b c d : ℂ) := by
  rcases fin_four_cases a with rfl | rfl | rfl | rfl
  · exact supertrace_four_0 C hanti hsq b c d
  · exact supertrace_four_1 C hanti hsq b c d
  · exact supertrace_four_2 C hanti hsq b c d
  · exact supertrace_four_3 C hanti hsq b c d

/-- **`levi` is the sign of a permutation**: for `σ` a permutation of `{0, 1, 2, 3}`,
`levi (σ 0) (σ 1) (σ 2) (σ 3) = sign σ`. Checked over all 24 permutations by `decide`. -/
theorem levi_perm (σ : Equiv.Perm (Fin 4)) :
    levi (σ 0) (σ 1) (σ 2) (σ 3) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
  revert σ; decide

end RicciFlow.Gauge.CliffordSupertrace
