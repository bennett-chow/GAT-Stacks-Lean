/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Evaluation of a homogeneous polynomial under scalar multiplication
-/

namespace MvPolynomial

variable {ι R : Type*} [CommSemiring R] {p : MvPolynomial ι R} {d : ℕ}

/-- Evaluation of a homogeneous polynomial scales by its degree, even at scalar zero. -/
theorem IsHomogeneous.eval_smul (hp : p.IsHomogeneous d) (c : R) (v : ι → R) :
    eval (c • v) p = c ^ d * eval v p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hd : s.degree = d := by
    simpa only [Finsupp.degree_eq_weight_one, ← Pi.one_def] using hp (mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
  ac_rfl

end MvPolynomial
