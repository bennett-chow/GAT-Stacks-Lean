/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the resolution and metric indices.
-/
import LocalPullback

/-! # Two Cartier multiples of the same Weil divisor

The normalized pullback can be computed at the multiple used for the
metric. The multiple used to present the klt equations may be different.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]

/-- Order of a positive or zeroth power, with the order extended by zero
away from the primes. -/
theorem order_power (x : X) {d : X.functionField} (hd : d ≠ 0) (n : ℕ) :
    Scheme.ord (d ^ n) x = (n : ℤ) * Scheme.ord d x := by
  induction n with
  | zero =>
    have he := Scheme.ord_mul (x := x) (one_ne_zero : (1 : X.functionField) ≠ 0) hd
    rw [one_mul] at he
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ hd) hd, ih, Nat.cast_succ, add_mul, one_mul]

/-- Raise an equation on its own open set. -/
theorem local_equation_power {v : X → ℤ} {x : X} {d : X.functionField}
    (h : LocalEquation v x d) (n : ℕ) :
    LocalEquation (fun y => (n : ℤ) * v y) x (d ^ n) := by
  obtain ⟨hd, U, hx, ho⟩ := h
  refine ⟨pow_ne_zero _ hd, U, hx, ?_⟩
  intro y hy hcod
  rw [order_power y hd n, ho y hy hcod]

variable [CompactSpace M] [CompactSpace X] {p : M ⟶ X}
  {e : X.functionField ≃+* M.functionField}

/-- At the center of each point use the two local equations raised to
the opposite powers. This also works when the center is not a prime. -/
theorem pullback_index (he : respects_stalks p e)
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (K : X → ℤ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : ∀ x, ∃ d, LocalEquation (fun y => (a : ℤ) * K y) x d)
    (h₂ : ∀ x, ∃ d, LocalEquation (fun y => (b : ℤ) * K y) x d)
    {P R : AlgebraicCycle M ℤ} (hP : PullbackOrders p e (fun y => (a : ℤ) * K y) P)
    (hR : PullbackOrders p e (fun y => (b : ℤ) * K y) R) (y : M) :
    (P y : ℝ) / a = (R y : ℝ) / b := by
  let w := fun x => (b : ℤ) * ((a : ℤ) * K x)
  have hw (x) : ∃ d, LocalEquation w x d := by
    obtain ⟨d, hd⟩ := h₁ x
    exact ⟨d ^ b, local_equation_power hd b⟩
  obtain ⟨S, hS, _⟩ := local_pullback p e he hn w hw
  obtain ⟨d, hd⟩ := h₁ (p y)
  obtain ⟨f, hf⟩ := h₂ (p y)
  have h₁' := hS.2 y _ (local_equation_power hd b)
  have h₂' : LocalEquation w (p y) (f ^ a) := by
    have hw' : w = fun x => (a : ℤ) * ((b : ℤ) * K x) := funext fun x => mul_left_comm _ _ _
    rw [hw']
    exact local_equation_power hf a
  have eq := h₁'.symm.trans (hS.2 y _ h₂')
  rw [map_pow, map_pow, order_power y (map_ne_zero e |>.mpr hd.1),
    order_power y (map_ne_zero e |>.mpr hf.1), ← hP.2 _ _ hd, ← hR.2 _ _ hf] at eq
  apply (div_eq_div_iff (by positivity : (a : ℝ) ≠ 0) (by positivity : (b : ℝ) ≠ 0)).mpr
  rw [mul_comm (P y : ℝ), mul_comm (R y : ℝ)]
  exact_mod_cast eq

end MMPCheck.Projective
end
