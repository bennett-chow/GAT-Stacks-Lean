import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The arithmetic of the smooth H4 Gårding assembly

`assemble_garding` sums per-piece bounds into one estimate. It is stated for abstract real
functionals, so that the large Sobolev norm terms of the concrete estimate never enter the
arithmetic.
-/

namespace IndexTheory.Analysis.S02aGarding

/-- **Abstract assembly.** If `H4 x ≤ B₃ x + Σ_p Σ_l f p l x` and each piece obeys
`f p l x ≤ K_{p,l} (A₃ x + pd (k p) l x + B₃ x)`, then
`H4 x ≤ K (A₃ x + Σ_k Σ_l pd k l x + B₃ x)` for one constant `K`. -/
theorem assemble_garding {X P J₀ L : Type*} [Fintype P] [Fintype J₀] [Fintype L]
    (k : P → J₀) (H4 A₃ B₃ : X → ℝ) (f : P → L → X → ℝ) (pd : J₀ → L → X → ℝ)
    (hA₃ : ∀ x, 0 ≤ A₃ x) (hB₃ : ∀ x, 0 ≤ B₃ x) (hpd : ∀ j l x, 0 ≤ pd j l x)
    (hg : ∀ x, H4 x ≤ B₃ x + ∑ p, ∑ l, f p l x)
    (hpiece : ∀ p l, ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ x, f p l x ≤ Kp * (A₃ x + pd (k p) l x + B₃ x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, H4 x ≤ K * (A₃ x + (∑ j, ∑ l, pd j l x) + B₃ x) := by
  classical
  choose Kp hKp hKpb using hpiece
  refine ⟨1 + ∑ p, ∑ l, Kp p l,
    add_nonneg zero_le_one (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun l _ => hKp p l), ?_⟩
  intro x
  set Δ := ∑ j, ∑ l, pd j l x with hΔdef
  set S := A₃ x + Δ + B₃ x with hSdef
  have hΔ : 0 ≤ Δ := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hpd j l x
  have hS : 0 ≤ S := by have := hA₃ x; have := hB₃ x; linarith
  have hpdle : ∀ j l, pd j l x ≤ Δ := fun j l =>
    (Finset.single_le_sum (f := fun l' => pd j l' x) (fun l' _ => hpd j l' x)
      (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun j' => ∑ l', pd j' l' x)
        (fun j' _ => Finset.sum_nonneg fun l' _ => hpd j' l' x) (Finset.mem_univ j))
  have hterm : ∀ p l, f p l x ≤ Kp p l * S := fun p l =>
    (hKpb p l x).trans (mul_le_mul_of_nonneg_left (by linarith [hpdle (k p) l]) (hKp p l))
  have hsum : ∑ p, ∑ l, f p l x ≤ (∑ p, ∑ l, Kp p l) * S := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => hterm p l
  have hB : B₃ x ≤ S := by have := hA₃ x; linarith
  calc H4 x ≤ B₃ x + ∑ p, ∑ l, f p l x := hg x
    _ ≤ S + (∑ p, ∑ l, Kp p l) * S := add_le_add hB hsum
    _ = (1 + ∑ p, ∑ l, Kp p l) * S := by rw [add_mul, one_mul]

end IndexTheory.Analysis.S02aGarding
